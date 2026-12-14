#!/usr/bin/env python3
"""Checks that need compiled modules. Run after `lake build`.

Compare declaration kinds, universes, type expressions, and definition bodies
for the statements in the two modules. Check the transitive axiom sets in
the proof module. These checks trust the compiled modules. Use the separate
verify-comparator.sh script to replay the proofs.
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

def challenge_definitions():
    """Read this project's simple top-level namespace and definition syntax."""
    stack, definitions = [], []
    for line in (ROOT / "Challenge.lean").read_text(encoding="utf-8").splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop() != line.split()[1]:
                raise SystemExit("inconsistent namespace in Challenge.lean")
        elif match := re.match(r"^(?:noncomputable )?(?:def|abbrev) (\S+)", line):
            definitions.append(".".join(stack + [match[1]]))
    if stack or not definitions:
        raise SystemExit("could not read Challenge.lean declarations")
    return definitions


DEFINITIONS = challenge_definitions()

DUMP = """import {module}
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let definitions : List Name := [{definitions}]
  let theorems : List Name := [{theorems}]
  for n in definitions do
    let some ci := env.find? n | throwError "missing declaration {{n}}"
    let kind := match ci with
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    IO.println s!"{{kind}} {{n}} levels {{ci.levelParams}}"
    IO.println s!"  type {{ci.type.hash}} {{ci.type}}"
    match ci.value? with
    | some v => IO.println s!"  body {{v.hash}} {{v}}"
    | none => throwError "{{n}} has no body"
  for n in theorems do
    let some ci := env.find? n | throwError "missing declaration {{n}}"
    IO.println s!"statement {{n}} levels {{ci.levelParams}}"
    IO.println s!"  type {{ci.type.hash}} {{ci.type}}"
"""

AXIOMS = """import {module}
{commands}
"""


def lean(source: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "check.lean"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT, capture_output=True, text=True,
        )
    if result.returncode != 0:
        sys.stderr.write(result.stdout + result.stderr)
        raise SystemExit("error: lean failed; has the project been built?")
    return result.stdout


def names(items):
    return ", ".join("`" + item for item in items)


def main() -> None:
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--challenge", default=config["challenge_module"])
    parser.add_argument("--solution", default=config["solution_module"])
    parser.add_argument("--theorem", action="append",
                        help="default: theorem_names in comparator.json")
    arguments = parser.parse_args()
    theorems = arguments.theorem or config["theorem_names"]
    permitted = set(config["permitted_axioms"])

    dumps = {}
    for module in (arguments.challenge, arguments.solution):
        dumps[module] = lean(DUMP.format(
            module=module, definitions=names(DEFINITIONS), theorems=names(theorems)))
    challenge, solution = dumps[arguments.challenge], dumps[arguments.solution]
    expected_lines = 3 * len(DEFINITIONS) + 2 * len(theorems)
    if len(challenge.splitlines()) != expected_lines:
        sys.stderr.write(challenge)
        raise SystemExit("error: unexpected output for the challenge module")
    if challenge != solution:
        for left, right in zip(challenge.splitlines(), solution.splitlines()):
            if left != right:
                print(f"- {arguments.challenge}: {left[:200]}")
                print(f"+ {arguments.solution}: {right[:200]}")
        raise SystemExit("error: statements or definitions differ")
    print(f"same terms through {arguments.challenge} and {arguments.solution}:")
    for line in challenge.splitlines():
        if not line.startswith("  "):
            print("  " + line)

    output = lean(AXIOMS.format(
        module=arguments.solution,
        commands="\n".join(f"#print axioms {name}" for name in theorems)))
    found = {}
    for line in output.splitlines():
        match = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]", line.strip())
        if match:
            found[match.group(1)] = {a.strip() for a in match.group(2).split(",")}
        elif re.fullmatch(r"'(.+)' does not depend on any axioms", line.strip()):
            found[line.strip().split("'")[1]] = set()
    failed = False
    for name in theorems:
        if name not in found:
            sys.stderr.write(output)
            raise SystemExit(f"error: no axiom report for {name}")
        extra = found[name] - permitted
        print(f"axioms of {name}: {sorted(found[name])}")
        if extra:
            print(f"error: {name} uses axioms outside the permitted set: {sorted(extra)}")
            failed = True
    if failed:
        raise SystemExit(1)
    print("build checks passed")


if __name__ == "__main__":
    main()
