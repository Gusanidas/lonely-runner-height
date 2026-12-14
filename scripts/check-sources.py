#!/usr/bin/env python3
"""Static checks that need no Lean and no build.

1. Every .lean file outside .git and .lake is a regular UTF-8 file, starts
   with the `module` keyword and has at most 10,000 lines.
2. Challenge.lean is within Palomar's limits (1,000 lines and 100 KiB) and
   contains exactly one `sorry` per compared theorem.
3. No other .lean file contains `sorry`, `admit`, `native_decide`, or an
   `axiom` declaration.
4. Challenge imports only Mathlib. Both entry points include every
   listed theorem in the LonelyRunnerHeight namespace.
5. comparator.json has the required shape, and its axiom list is the
   standard three.

Run from anywhere: python3 scripts/check-sources.py
"""
import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
problems = []


def project_files():
    found = []
    for directory, subdirs, names in os.walk(ROOT, followlinks=False):
        subdirs[:] = sorted(d for d in subdirs if d not in {".git", ".lake"})
        for name in sorted(names):
            found.append(Path(directory) / name)
    return found


def strip_comments(text):
    """Remove block comments (nested) and line comments."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def first_token(text):
    """The first token after whitespace and ordinary comments."""
    i = 0
    while i < len(text):
        if text[i] in " \r\n":
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end + 1
        elif text.startswith("/-", i) and not text.startswith(("/--", "/-!"), i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            return re.match(r"[A-Za-z_]+", text[i:])
    return None


artifacts = project_files()
files = [p for p in artifacts if p.suffix == ".lean"]
sources = {}
for path in files:
    rel = path.relative_to(ROOT).as_posix()
    if path.is_symlink() or not path.is_file():
        problems.append(f"{rel}: not a regular file")
        continue
    try:
        text = path.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        problems.append(f"{rel}: not valid UTF-8")
        continue
    sources[rel] = text
    token = first_token(text)
    if token is None or token.group() != "module":
        problems.append(f"{rel}: does not start with `module`")
    lines = text.count("\n") + int(bool(text) and not text.endswith("\n"))
    if lines > 10_000:
        problems.append(f"{rel}: {lines} lines, over 10,000")
    code = strip_comments(text)
    words = re.findall(r"(?<![A-Za-z0-9_.'])(sorry|admit|native_decide)(?![A-Za-z0-9_'])", code)
    axioms = re.findall(r"(?m)^\s*(?:private\s+|public\s+)?axiom\s", code)
    if rel == "Challenge.lean":
        if words.count("sorry") != len(words):
            problems.append(f"{rel}: unexpected {sorted(set(words) - {'sorry'})}")
    elif words:
        problems.append(f"{rel}: contains {sorted(set(words))}")
    if axioms:
        problems.append(f"{rel}: declares an axiom")

for artifact in artifacts:
    if artifact.suffix in {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}:
        problems.append(f"{artifact.relative_to(ROOT)}: compiled artifact")

config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
allowed_keys = {"challenge_module", "solution_module", "theorem_names",
                "definition_names", "permitted_axioms", "enable_nanoda"}
if set(config) - allowed_keys:
    problems.append(f"comparator.json: unexpected keys {sorted(set(config) - allowed_keys)}")
if set(config.get("permitted_axioms", [])) != STANDARD_AXIOMS:
    problems.append("comparator.json: permitted_axioms is not the standard three")
theorems = config.get("theorem_names", [])
if not theorems:
    problems.append("comparator.json: theorem_names is empty")
if config.get("definition_names"):
    problems.append("comparator.json: definition_names should be empty here")

challenge = sources.get("Challenge.lean", "")
solution = sources.get("Solution.lean", "")
size = len(challenge.encode("utf-8"))
lines = challenge.count("\n")
if lines > 1000 or size > 100 * 1024:
    problems.append(f"Challenge.lean: {lines} lines, {size} bytes: over the hard limit")
n_sorry = len(re.findall(r"\bsorry\b", strip_comments(challenge)))
if n_sorry != len(theorems):
    problems.append(f"Challenge.lean: {n_sorry} sorry for {len(theorems)} compared theorems")
for name in theorems:
    short = name.rsplit(".", 1)[-1]
    if not re.search(rf"(?m)^theorem {re.escape(short)}\b", challenge):
        problems.append(f"Challenge.lean: no theorem {short}")
imports = lambda text: re.findall(r"(?m)^(?:public )?import .*$", text)
if imports(challenge) != ["public import Mathlib"]:
    problems.append("Challenge.lean: expected exactly one Mathlib import")
if config.get("challenge_module") != "Challenge" or config.get("solution_module") != "Solution":
    problems.append("unexpected challenge or solution module")
for name, contents in [("Challenge", challenge), ("Solution", solution)]:
    declarations = re.findall(r"(?m)^theorem (\w+)", strip_comments(contents))
    if ["LonelyRunnerHeight." + n for n in declarations] != theorems:
        problems.append(f"{name}.lean: unexpected list of declarations")
    if "namespace LonelyRunnerHeight" not in contents:
        problems.append(f"{name}.lean: missing namespace")

print(f"{len(files)} Lean files; Challenge.lean: {lines} lines, {size} bytes "
      f"(preferred: at most 300 lines and 32 KiB)")
if problems:
    print("\n".join("PROBLEM " + p for p in problems))
    sys.exit(1)
print("source checks passed")
