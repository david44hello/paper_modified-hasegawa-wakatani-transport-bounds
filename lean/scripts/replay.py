#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 1.00 - Replay split modules in batches, then check one shared export with six tools.
"""Replay Transport, or split the same procedure across serial invocations.

No arguments run all stages. For a staged run, choose a new identifier and use
prepare ID, batch ID FIRST LAST (1-based inclusive), export ID, check ID TOOL,
then summary ID. The prepare output gives the range and tool names.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import uuid

from audit import ROOT, headers, require
from check_export import CHECKS, analyze, check_one, digest, read_targets, verdict

BUILD = ROOT / ".lake/build/lib/lean"
RUNS = ROOT / ".lake/kernel_replay"
SCRIPTS = ROOT / "scripts"
EXPORT = "Transport_export.ndjson"


def modules():
    source = sorted((ROOT / "Transport").rglob("*.lean"))
    leaves = [".".join(path.relative_to(ROOT).with_suffix("").parts) for path in source]
    parents = {item.rsplit(".", 1)[0] for item in leaves}
    require(leaves and not parents.intersection(leaves), "Unexpected nested library target")
    return ["Transport", *leaves]


def artifact(module):
    return (BUILD / module.replace(".", "/")).with_suffix(".olean")


def snapshot():
    paths = [ROOT / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                                      "FROZEN_STATEMENTS_SHA256SUMS")]
    paths += [SCRIPTS / name for name in ("kernel_replay.sh", "replay.py", "check_export.py",
                                        "ListConstants.lean.inc", "audit.py")]
    inventory = modules()
    found = set((BUILD / "Transport").rglob("*.olean"))
    require(found == {artifact(name) for name in inventory[1:]}, "Module inventory mismatch")
    for name in inventory:
        paths.append((ROOT / name.replace(".", "/")).with_suffix(".lean"))
        base = artifact(name)
        paths.extend([base, Path(str(base) + ".server"), Path(str(base) + ".private")])
    checksum = hashlib.sha256()
    for path in paths:
        checksum.update(f"{digest(path)}  {path.relative_to(ROOT)}\n".encode())
    return checksum.hexdigest()


def save(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2, sort_keys=True)
        stream.write("\n")


def read(path):
    return json.loads(path.read_text())


def toolchain():
    base = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    tools = base / "bin"
    files = ["lean", "leanexport", *CHECKS]
    return dict(path=str(tools), binaries={name: digest(tools / name) for name in files})


def inventory(directory, names, tools):
    helper = directory / "ListConstants.lean"
    helper.write_bytes((SCRIPTS / "ListConstants.lean.inc").read_bytes())
    listing = directory / "constants.jsonl"
    files = [artifact(name) for name in names]
    with listing.open("xb") as output:
        subprocess.run([tools / "lean", "-j1", "--run", helper, *files], check=True, stdout=output)
    with listing.open() as stream:
        origins = {Path(json.loads(line)["file"]) for line in stream}
    # leanchecker matches name prefixes. The import-only parent is not a separate replay.
    require(origins == set(files[1:]), "Expected declarations in each leaf and none in the root")
    targets, skipped = read_targets(listing)
    requested = headers(ROOT / "Transport/Paper/Statements.lean").keys()
    require(requested <= targets.keys(), "Missing statement in export list")
    return dict(sha256=digest(listing), safe=len(targets), skipped=skipped)


def prepare(directory):
    directory.mkdir(parents=True, exist_ok=False)
    print(f"Run directory {directory}", flush=True)
    subprocess.run(["lake", "--no-build", "build", "Transport"], check=True)
    before = snapshot()
    names = modules()
    tools = toolchain()
    info = inventory(directory, names, Path(tools["path"]))
    require(snapshot() == before, "Inputs changed during preparation")
    save(directory / "plan.json", dict(snapshot=before, modules=names, inventory=info, tools=tools))
    print(f"Replay modules 1 to {len(names)-1}. The root only imports definitions and proofs.")
    print("Export tools", *CHECKS)
    print("Snapshot", before, "inventory", info, flush=True)


def verify_plan(directory):
    plan = read(directory / "plan.json")
    require(plan["modules"] == modules() and snapshot() == plan["snapshot"], "Replay inputs changed")
    require(digest(directory / "constants.jsonl") == plan["inventory"]["sha256"], "Inventory changed")
    return plan


def verify_tool(plan, name):
    tool = Path(plan["tools"]["path"]) / name
    require(digest(tool) == plan["tools"]["binaries"][name], f"Binary changed for {name}")
    return tool


def lake_environment(plan):
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    require(path, "Empty Lean search path")
    return dict(os.environ, LEAN_SYSROOT=str(Path(plan["tools"]["path"]).parent), LEAN_PATH=path)


def replay_one(tool, directory, name, env):
    log = directory / (name + ".log")
    with log.open("wb") as output:
        subprocess.run([tool, "-v", name], env=env, stdout=output, stderr=subprocess.STDOUT, check=True)
    require(log.read_text().splitlines() == ["replaying " + name], f"Unexpected replay output in {log}")
    return digest(log)


def completed(directory, plan):
    done = set()
    for file in directory.glob("batch-*.json"):
        result = read(file)
        require(result["snapshot"] == plan["snapshot"], "Batch snapshot mismatch")
        for name, checksum in result["logs"].items():
            require(name not in done and name in plan["modules"][1:], f"Invalid replay entry {name}")
            require(digest(directory / (name + ".log")) == checksum, f"Replay log changed for {name}")
            done.add(name)
    return done


def batch(directory, first, last):
    plan = verify_plan(directory)
    require(1 <= first <= last < len(plan["modules"]), "Range outside module list")
    chunk = plan["modules"][first:last+1]
    require(completed(directory, plan).isdisjoint(chunk), "Overlapping replay ranges")
    tool = verify_tool(plan, "leanchecker")
    env = lake_environment(plan)
    logs = {}
    for index, name in enumerate(chunk, first):
        print(f"{index} {name}", flush=True)
        logs[name] = replay_one(tool, directory, name, env)
    require(snapshot() == plan["snapshot"], "Inputs changed during replay")
    save(directory / f"batch-{first}-{last}.json", dict(snapshot=plan["snapshot"], logs=logs))
    print(f"PASS replay {first} through {last} at {plan['snapshot']}", flush=True)


def all_replayed(directory, plan):
    missing = set(plan["modules"][1:]) - completed(directory, plan)
    require(not missing, f"Incomplete replay, missing {len(missing)} modules")


def export(directory):
    plan = verify_plan(directory)
    all_replayed(directory, plan)
    targets, _ = read_targets(directory / "constants.jsonl")
    tool = verify_tool(plan, "leanexport")
    path, log = directory / EXPORT, directory / "leanexport.log"
    env = lake_environment(plan)
    with path.open("xb") as output, log.open("xb") as errors:
        subprocess.run([tool, *plan["modules"], "--", *targets], env=env, check=True,
                       stdout=output, stderr=errors)
    require(not log.stat().st_size, f"Unexpected exporter output in {log}")
    result = analyze(path, targets.values())
    require(snapshot() == plan["snapshot"], "Inputs changed during export")
    save(directory / "export.json", result)
    print("PASS export", result, flush=True)


def run_checker(directory, label):
    plan = verify_plan(directory)
    verify_tool(plan, label)
    info = read(directory / "export.json")
    receipt = directory / (label + ".json")
    require(not receipt.exists(), f"Already checked {label}")
    result = check_one(label, directory, plan["tools"]["path"], directory / EXPORT, info)
    require(snapshot() == plan["snapshot"], "Inputs changed during export check")
    save(receipt, result)
    print("PASS", result, flush=True)


def summary(directory):
    plan = verify_plan(directory)
    all_replayed(directory, plan)
    report = read(directory / "export.json")
    require(report["sha256"] == digest(directory / EXPORT), "Export changed")
    require(report["requested"] == plan["inventory"]["safe"], "Target count mismatch")
    print("Export", report)
    for label in CHECKS:
        receipt = read(directory / (label + ".json"))
        log = directory / (label + ".log")
        require(receipt == dict(checker=label, binary_sha256=plan["tools"]["binaries"][label],
                                export_sha256=report["sha256"], log_sha256=digest(log),
                                verdict="PASS"), f"Receipt mismatch for {label}")
        verdict(label, log.read_text(), report)
        print(f"PASS {label} {receipt['binary_sha256']}")
    print(f"PASS {len(plan['modules'])-1} replayed modules, one import-only root, "
          f"{len(CHECKS)} export runs on {report['sha256']}")


def test():
    sample = '{"meta":{}}\n{"in":1,"str":{"pre":0,"str":"Example"}}\n{"thm":{"name":1}}\n'
    with tempfile.TemporaryDirectory(dir=RUNS) as scratch:
        path = Path(scratch) / "sample.ndjson"
        path.write_text(sample)
        report = analyze(path, [("Example",)])
        verdict("lean4lean", "checked 1 declarations", report)
        for invalid in [lambda: analyze(path, [("Missing",)]),
                        lambda: verdict("lean4lean", "checked 2 declarations", report),
                        lambda: verdict("leanchecker", "SKIPPED", report)]:
            try:
                invalid()
            except ValueError:
                continue
            raise ValueError("Failed to reject an invalid export or checker verdict")
    print("Export inventory and verdict tests passed.")


def full():
    directory = RUNS / ("run." + uuid.uuid4().hex)
    prepare(directory)
    batch(directory, 1, len(modules()) - 1)
    export(directory)
    for label in CHECKS:
        run_checker(directory, label)
    summary(directory)


def main():
    os.chdir(ROOT)
    os.environ.update(LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    RUNS.mkdir(parents=True, exist_ok=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    actions = parser.add_subparsers(dest="action")
    for name in ("prepare", "batch", "export", "check", "summary"):
        sub = actions.add_parser(name)
        sub.add_argument("run")
        if name == "batch":
            sub.add_argument("first", type=int)
            sub.add_argument("last", type=int)
        if name == "check":
            sub.add_argument("label", choices=CHECKS)
    args = parser.parse_args()
    if args.test:
        return test()
    if args.action is None:
        return full()
    require(re.fullmatch(r"[a-zA-Z0-9_-]+", args.run), "Invalid run identifier")
    directory = RUNS / ("run." + args.run)
    if args.action == "batch":
        return batch(directory, args.first, args.last)
    if args.action == "check":
        return run_checker(directory, args.label)
    return {"prepare": prepare, "export": export, "summary": summary}[args.action](directory)


if __name__ == "__main__":
    try:
        main()
    except (OSError, StopIteration, KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Replay failed: {error}")
