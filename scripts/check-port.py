#!/usr/bin/env python3
"""Optional comparison for reviewers who have the December research archive.

Supply height-lean-review.zip as the only argument. No extraction or network
access is needed. The archive is not a build dependency.
"""
import argparse
import collections
import hashlib
import re
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
DIGEST = "622fff0c0781f60da2ac19db85668fa33b98e8173cb53cf356359912b1f55670"
BASE = "height-lean-review/"
EXTRA_IMPORTS = {
    "Pivots": "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise",
    "Directions": "Mathlib.Tactic.Ring",
    "LonelyRunner.ChebyshevBound": "Mathlib.Algebra.Order.Floor.Semifield",
}
EXPOSE = {
    "LonelyRunner.OverflowClasses": "stop_exists",
    "Height.Task10.Density": "qsmul_surjective",
    "LonelyRunner.PrimeBlocks": "stepsValid lastStep",
    "Height.Assembly.Endpoints": "every",
    "Height.Task9.Fractions": "quotientVec_ne_zero scaled_ne_zero scaled replace common quotientVec",
    "Height.Task10.Geometry": "fiber_endpoints parallelSetoid",
    "LonelyRunner.ValuationGraph": "vertex primeGain",
    "LonelyRunner.DenseGeometry": "denseSlope",
    "LonelyRunner.PrimeBlockCount": "smallDivisors",
    "LonelyRunner.DenseGraph": "upperEdges",
    "LonelyRunner.EnvelopeData": "envelopeBlocks " + " ".join(f"data{i}" for i in range(32)),
    "LonelyRunner.SlabTable": "gridEntry packedSlabGrid",
    "LonelyRunner.EnvelopeNorm": "expLower",
    "LonelyRunner.DenseLayer": "denseRaw",
    "LonelyRunner.DeviationEval": "inRangeAt varianceQ",
}


def undo_port(name, text):
    if not text.startswith("module\n\n"):
        raise ValueError(f"unexpected header in {name}")
    text = text[len("module\n\n"):]
    text = text.replace("\n@[expose] public section\n", "", 1)
    if name == "Height.Task10.Density":
        text = text.replace("import all Height.Task7.Rows\n", "", 1)
    if name in EXTRA_IMPORTS:
        text = text.replace(f"public import {EXTRA_IMPORTS[name]}\n", "", 1)
    text = re.sub(r"^public import ", "import ", text, flags=re.M)
    for alias in EXPOSE.get(name, "").split():
        pattern = rf"^((?:noncomputable )?(?:def|lemma|theorem) {alias}(?=\s))"
        text = re.sub(pattern, r"private \1", text, flags=re.M)
    match = re.fullmatch(r"LonelyRunner\.PrimeData([1-5])", name)
    if match:
        text = re.sub(rf"\bband{match[1]}Row(\d+)\b", r"row\1", text)
        text = re.sub(r"^def row(\d+) ", r"private def row\1 ", text, flags=re.M)
    return text


def original_path(name):
    if name.startswith("Height."):
        prefix = "height_lean/"
    elif name.startswith("LonelyRunner."):
        prefix = "height_lean/integration/Task4/.lake/port/"
    elif name.startswith("StructuredSubset."):
        prefix = "structured_subset_lean/"
    else:
        prefix = "structured_subset/first_failure/"
    return BASE + prefix + name.replace(".", "/") + ".lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    path = parser.parse_args().archive
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Wrong archive digest")
    with ZipFile(path) as files:
        manifest = files.read(BASE + "SHA256SUMS").decode().splitlines()
        for line in manifest:
            expected, entry = line.split("  ", 1)
            if hashlib.sha256(files.read(BASE + entry)).hexdigest() != expected:
                raise SystemExit(f"Archive checksum failure for {entry}")
        replay = files.read(BASE + "height_lean/progress/round3-replay.txt").decode()
        names = re.findall(r"^Replayed (\S+) \(\d+\)", replay, re.M)
        if len(set(names)) != 352 or len(names) != 352:
            raise SystemExit("Unexpected replay manifest")
        counts = collections.Counter()
        errors = []
        for name in names:
            before = files.read(original_path(name)).decode()
            after = (ROOT / (name.replace(".", "/") + ".lean")).read_bytes().decode()
            if after == before:
                counts["unchanged"] += 1
            elif undo_port(name, after) == before:
                counts["ported"] += 1
            else:
                errors.append(name)
        print(f"Research archive SHA-256 {DIGEST}")
        print(f"Verified {len(manifest)} archive checksums and {len(names)} replayed module names")
        print(f"{counts['unchanged']} byte-identical modules, {counts['ported']} matching after port reversal")
        if errors:
            raise SystemExit("Unexpected changes in " + ", ".join(errors))
        print("Archive comparison passed")


if __name__ == "__main__":
    main()
