"""Reproduce the 1,202-row bound and match the five native Lean tables."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
PROOF_SHA256 = "ca977414c9ae3982300f9d2ce062ba0f5600eb00f296dd24bbc6bbdc175e8f2a"
TABLES = {
    "parentRows": "witness/matrix.txt",
    "displacementRows": "charged/displacements.txt",
    "aliceRows": "polished/Alice.txt",
    "bobRows": "polished/Bob.txt",
    "signingRows": "charged/Signing.txt",
}


def match_lean(archive, source):
    text = source.read_text()
    for name, path in TABLES.items():
        declaration = re.search(
            rf"^def {name} : Array String := #\[\n(.*?)\n\]$", text, re.M | re.S
        )
        if declaration is None:
            raise ValueError(f"Unable to read Lean table {name}")
        integers = []
        for line in declaration[1].splitlines():
            row = re.fullmatch(r'  "(-?\d+(?:,-?\d+)*)",?', line)
            if row is None:
                raise ValueError(f"Malformed row in Lean table {name}")
            integers.append(row[1].replace(",", " "))
        if ("\n".join(integers) + "\n").encode() != archive.read(path):
            raise ValueError(f"The Lean table {name} differs from {path}")
    print("All five native Lean tables match the proof archive.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run the proof checker with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4, choices=range(1, 65), metavar="N")
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--from-scratch", action="store_true", help="regenerate the reference list from the 81-row base")
    parser.add_argument("--direct", action="store_true", help="also visit each eligible pair without objective pruning")
    parser.add_argument("--independent", action="store_true", help="also run a second branch-and-bound on the full band")
    args = parser.parse_args()
    proof = HERE / "proof.zip"
    with proof.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != PROOF_SHA256:
            raise ValueError("The proof archive has a different SHA-256 digest.")
    lean = HERE.parents[2] / "lean/Lemmata/GrothendieckLowerBounds/Data3Charged.lean"
    with tempfile.TemporaryDirectory() as scratch, zipfile.ZipFile(proof) as archive:
        match_lean(archive, lean)
        archive.extractall(scratch)
        command = [sys.executable, "-B", "check.py", "--threads", str(args.threads),
                   "--compiler", args.compiler]
        for option in ("from_scratch", "direct", "independent"):
            if getattr(args, option):
                command.append("--" + option.replace("_", "-"))
        subprocess.run(command, cwd=scratch, check=True)


if __name__ == "__main__":
    main()
