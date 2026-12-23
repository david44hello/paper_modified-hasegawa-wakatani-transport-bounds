#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 1.00 - Check declaration names component by component and require explicit verdicts on a single export.
"""Export validation and single-checker commands for kernel_replay.sh."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

from audit import STANDARD, require

KINDS = (b'{"axiom":', b'{"def":', b'{"thm":', b'{"opaque":', b'{"quot":', b'{"inductive":')
CHECKS = {
    "leanchecker": ("--from-export", r"Lean default kernel accepts the solution", None),
    "leanchecker-paranoid": ("--from-export", r"Lean default kernel accepts the solution", None),
    "lean4lean": ("--import", r"checked (\d+) declarations\b", "lean4lean"),
    "nanoda_bin": (None, r"Checked (\d+) declarations with no typechecker errors\b", "nanoda"),
    "con-leche": ("--jobs=1", r"con-leche: accepted (\d+) declarations\b", "records"),
    "con-ron": ("--jobs=1", r"con-ron: accepted (\d+) declarations\b", "records"),
}


def digest(path):
    checksum = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            checksum.update(block)
    return checksum.hexdigest()


def read_targets(path):
    """A generated equation can be present in more than one module."""
    targets, skipped = {}, 0
    with path.open() as stream:
        for line in stream:
            record = json.loads(line)
            if record["skipped"]:
                skipped += 1
                continue
            literal, name = record["literal"], tuple(record["name"])
            require(name and targets.setdefault(literal, name) == name, f"Ambiguous name {literal}")
    require(targets, "Empty safe declaration list")
    return targets, skipped


def add_name(names, record):
    if "str" in record:
        part = record["str"]
        component = part["str"]
    else:
        part = record["num"]
        component = part["i"]
    names[record["in"]] = names[part["pre"]] + (component,)


def analyze(path, requested):
    """Validate each requested name and count declarations by checker convention."""
    names, declared, axioms = {0: ()}, set(), set()
    records = quotients = extra_members = 0
    with path.open("rb") as stream:
        metadata = json.loads(next(stream))["meta"]
        for line in stream:
            if line.startswith(b'{"in":'):
                add_name(names, json.loads(line))
            elif line.startswith(KINDS):
                (kind, body), = json.loads(line).items()
                records += 1
                if kind == "inductive":
                    members = body["types"] + body["ctors"] + body["recs"]
                    declared.update(names[item["name"]] for item in members)
                    extra_members += len(members) - 1
                else:
                    target = names[body["name"]]
                    declared.add(target)
                    quotients += kind == "quot"
                    if kind == "axiom":
                        axioms.add(target)
    missing = set(requested) - declared
    require(records and requested and not missing, f"Empty or incomplete export, missing {list(missing)[:5]}")
    extra = axioms - {tuple(name.split(".")) for name in STANDARD}
    require(not extra, f"Unexpected axioms in export {extra}")
    return dict(metadata=metadata, requested=len(set(requested)), records=records,
                axioms=sorted(".".join(parts) for parts in axioms), nanoda=records + extra_members,
                lean4lean=records - max(quotients - 1, 0), sha256=digest(path))


def checker_args(label, tool, path, summary):
    flag = CHECKS[label][0]
    if label != "nanoda_bin":
        return [tool, flag, path]
    config = path.with_suffix(".nanoda.json")
    data = dict(export_file_path=str(path.resolve()), use_stdin=False, num_threads=1,
                permitted_axioms=summary["axioms"], unpermitted_axiom_hard_error=True,
                nat_extension=True, string_extension=True, print_success_message=True)
    config.write_text(json.dumps(data))
    return [tool, config]


def verdict(label, log, summary):
    _, pattern, mode = CHECKS[label]
    matches = re.findall("^" + pattern, log, re.M)
    require(len(matches) == 1, f"{label} lacks a unique acceptance message")
    if mode:
        require(int(matches[0]) == summary[mode],
                f"{label} reported {matches[0]}, expected {summary[mode]} declarations")


def check_one(label, directory, tools, path, summary):
    binary = Path(tools) / label
    checksum = digest(binary)
    args = checker_args(label, binary, path, summary)
    require(digest(path) == summary["sha256"], "Export digest changed before checking")
    log = directory / f"{label}.log"
    with log.open("wb") as output:
        subprocess.run(args, stdout=output, stderr=subprocess.STDOUT, check=True)
    verdict(label, log.read_text(), summary)
    require(digest(path) == summary["sha256"], "Export digest changed during checking")
    require(digest(binary) == checksum, "Checker binary changed")
    return dict(checker=label, binary_sha256=checksum, export_sha256=summary["sha256"],
                log_sha256=digest(log), verdict="PASS")
