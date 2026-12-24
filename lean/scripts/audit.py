#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 1.20 - The compared theorems are those of comparator.json.
# version 1.10 - Require one printed type as well as one dependency report for each declared theorem.
"""Audit Transport.Paper. Run from scripts/check.sh for the full build."""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/transport-audit"
PREFIX = "Transport.Paper."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
BANNED = re.compile(
    r"\b(?:admit|sorryAx|sorry|native_decide|unsafe|extern|implemented_by|csimp|axiom|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
REPORT = re.compile(
    r"^'([\w.']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sources():
    def fail(error):
        raise error
    for directory, subdirs, files in os.walk(ROOT, onerror=fail):
        subdirs[:] = [name for name in subdirs if name not in {".git", ".lake", "versions"}]
        for name in files:
            if name.endswith(".lean"):
                yield Path(directory) / name


def scan():
    for path in sources():
        relative = path.relative_to(ROOT)
        source = path.read_text(encoding="utf-8")
        if relative == Path("RegistryChallenge.lean"):
            source, count = re.subn(r"^  sorry$", "", source, flags=re.M)
            require(count == len(TARGETS), "Unexpected number of challenge placeholders")
        match = BANNED.search(source)
        if match:
            line = source.count("\n", 0, match.start()) + 1
            raise ValueError(f"{relative}:{line} contains {match.group()!r}")
        require(re.search(r"^module$", source, re.M), f"{relative} lacks module mode")


def headers(path):
    """The frozen file uses column-one names and line-final proof assignments."""
    source = path.read_text(encoding="utf-8")
    pattern = r"^theorem (\w+)\s.*? :=(?: by)?$"
    entries = {}
    for match in re.finditer(pattern, source, re.M | re.S):
        name = PREFIX + match[1]
        require(name not in entries, f"Duplicate theorem {name}")
        entries[name] = match[0].removesuffix(" by")
    require(entries and len(entries) == source.count("\ntheorem "), f"Malformed headers in {path}")
    return entries


def comparison(statements):
    config = json.loads((ROOT / "comparator.json").read_text())
    expected = dict(challenge_module="RegistryChallenge", solution_module="Transport",
                    theorem_names=TARGETS, definition_names=[], permitted_axioms=sorted(STANDARD))
    require(len(set(TARGETS)) == len(TARGETS) == 52, "Unexpected number of compared theorems")
    config["permitted_axioms"] = sorted(config["permitted_axioms"])
    require(config == expected, "Comparator configuration has changed")
    challenge = headers(ROOT / "RegistryChallenge.lean")
    require(challenge == {key: statements[key] for key in TARGETS}, "Challenge headers differ")


def read_maps(names):
    references = {name: [] for name in names}
    identifiers = set()
    for file in ("CLAIM_MAP.tsv", "PROOF_STEPS.tsv"):
        with (ROOT / file).open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t", strict=True):
                key, status = row["id"], row["status"]
                require(None not in row and None not in row.values(), f"Malformed row {key}")
                require(key and key not in identifiers, f"Empty or duplicate id {key}")
                identifiers.add(key)
                require(status in {"PROVED", "NOT COUNTED"}, f"Unexpected status for {key}")
                require(row["scope"] and row["claim"], f"Missing scope or claim for {key}")
                targets = row["lean_declaration"].split("; ") if row["lean_declaration"] else []
                require(targets or status == "NOT COUNTED", f"Missing proof for {key}")
                for name in targets:
                    require(name in references, f"Unknown theorem {name} in {key}")
                    require(key not in references[name], f"Duplicate reference to {name} in {key}")
                    references[name].append(key)
    absent = [name for name in names if not references[name]]
    require(not absent, f"Missing theorem references {absent}")
    return references


def commands(name):
    return f"#check @{name}\n#print axioms {name}\n"


def query(names):
    start = (ROOT / "PrintAxioms.lean").read_text(encoding="utf-8")
    first = re.findall(r"^#check @([\w.]+)$", start, re.M)
    require(set(TARGETS) <= set(first) <= set(names) and len(set(first)) == len(first),
            "Unexpected headline theorems")
    require(start[start.index("#check"):] == "".join(map(commands, first)),
            "Headline commands must pair each type with its axiom report")
    return start + "".join(commands(name) for name in names if name not in first)


def parse_reports(output, names):
    reports = {}
    for name, listing in REPORT.findall(output):
        require(name not in reports, f"Duplicate axiom report for {name}")
        axioms = {item.strip() for item in listing.split(",")} if listing else set()
        require(axioms <= STANDARD, f"{name} has unexpected dependencies {axioms - STANDARD}")
        reports[name] = sorted(axioms)
    difference = set(names) ^ reports.keys()
    require(not difference, f"Axiom inventory mismatch {difference}")
    return reports


def check_types(output, names):
    printed = re.findall(r"^@?(Transport\.Paper\.\w+)(?:\.\{[^}]*\})?\s*:", output, re.M)
    difference = set(names) ^ set(printed)
    require(not difference and len(printed) == len(names),
            f"Missing, unexpected or duplicate printed types {difference}")


def probe(content):
    OUT.mkdir(parents=True, exist_ok=True)
    query_file = OUT / "Audit.lean"
    if not query_file.exists() or query_file.read_text() != content:
        query_file.write_text(content, encoding="utf-8")
    output = OUT / "probe.log"
    with output.open("wb") as stream:
        result = subprocess.run(["lake", "env", "lean", "-j1", str(query_file.relative_to(ROOT))],
                                cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"Lean failed with exit {result.returncode}, see {output}")
    return output.read_text(encoding="utf-8")

def render(references, reports):
    lines = ["# Axiom dependencies for radial transport", "",
             "Generated from the type and axiom probe for Transport.Paper. "
             "The table includes supporting lemmas. A row records a proof of the stated implication "
             "with its hypotheses. The maps explain the scope of each use.", "",
             "| # | Theorem | Map entries | Status | Kernel axioms |",
             "|---:|---|---|---|---|"]
    for index, (name, keys) in enumerate(references.items(), 1):
        dependencies = ", ".join(reports[name]) or "None"
        lines.append(f"| {index} | {name} | {', '.join(keys)} | PROVED | {dependencies} |")
    return "\n".join(lines) + "\n"


def test_parser():
    names = ["Transport.Paper.example", "Transport.Paper.other"]
    first = f"'{names[0]}' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
    second = f"'{names[1]}' does not depend on any axioms\n"
    good = first + second
    check_types("Transport.Paper.example : True\n@Transport.Paper.other : False\n", names)
    require(parse_reports(good, names) == {names[0]: sorted(STANDARD), names[1]: []},
            "Wrapped list parse failure")
    for invalid in [first, good + second, good.replace("propext", "sorryAx"),
                    good.replace("propext", "newAssumption"), first + second.replace("other", "extra")]:
        try:
            parse_reports(invalid, names)
        except ValueError:
            continue
        raise ValueError("Accepted an invalid report")


def run(args):
    scan()
    rows = headers(ROOT / "Transport/Paper/Statements.lean")
    comparison(rows)
    references = read_maps(rows)
    content = query(rows)
    if args.test:
        test_parser()
        print(f"Source, maps, comparison headers and parser tests passed for {len(rows)} theorems.")
        return
    subprocess.run(["lake", "build", "Transport"], cwd=ROOT, check=True)
    output = probe(content)
    check_types(output, rows)
    reports = parse_reports(output, rows)
    report = render(references, reports)
    (OUT / "AUDIT.md").write_text(report, encoding="utf-8")
    (OUT / "CLAIMS.json").write_text(json.dumps(reports, indent=2, sort_keys=True) + "\n")
    if args.initial:
        print("Initial report generated in .lake/transport-audit/AUDIT.md.")
    else:
        require((ROOT / "AUDIT.md").read_bytes() == report.encode(), "AUDIT.md differs from Lean")
        print(f"Verified {len(rows)} theorem reports against AUDIT.md using only standard axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--test", action="store_true", help="check sources and parser without Lean")
    modes.add_argument("--initial", action="store_true", help="generate the first audit for inspection")
    try:
        run(parser.parse_args())
    except (KeyError, OSError, ValueError, csv.Error, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")


if __name__ == "__main__":
    main()
