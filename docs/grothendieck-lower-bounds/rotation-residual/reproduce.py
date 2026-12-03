"""Replay the December 3 bounds using the two archives shipped with the entry."""

import argparse
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent


def match_lean(scratch):
    source = (
        HERE.parents[2] / "lean/Lemmata/GrothendieckLowerBounds/Data3ChangedParent.lean"
    )
    text = source.read_text()
    for name, file in [
        ("displacementRows", scratch / "fresh-displacements.txt"),
        ("aliceRows", scratch / "tables/Alice.txt"),
        ("bobRows", scratch / "tables/Bob.txt"),
        ("signingRows", scratch / "tables/Signing.txt"),
    ]:
        table = re.search(
            rf"^def {name} : Array String := #\[\n(.*?)\n\]$", text, re.M | re.S
        )
        if table is None:
            raise ValueError(f"Missing Lean table {name}")
        rows = [
            re.fullmatch(r'  "(-?\d+(?:,-?\d+)*)",?', line)
            for line in table[1].splitlines()
        ]
        if any(row is None for row in rows):
            raise ValueError(f"Malformed Lean table {name}")
        actual = [list(map(int, row[1].split(","))) for row in rows]
        expected = [
            list(map(int, line.split())) for line in file.read_text().splitlines()
        ]
        if actual != expected:
            raise ValueError(f"The Lean table {name} differs from the replay")
    table = re.search(
        r"^def correctionRows : Array \(Array \(Nat × Int\)\) := #\[\n(.*?)\n\]$",
        text,
        re.M | re.S,
    )
    if table is None:
        raise ValueError("Missing Lean table correctionRows")
    encoded = []
    for line in table[1].splitlines():
        if not re.fullmatch(r"  #\[(?:\(\d+, -?\d+\)(?:, \(\d+, -?\d+\))*)?\],?", line):
            raise ValueError("Malformed sparse Lean row")
        encoded.append(
            [(int(i), int(v)) for i, v in re.findall(r"\((\d+), (-?\d+)\)", line)]
        )
    expected = [
        [(i, int(v)) for i, v in enumerate(line.split()) if int(v)]
        for line in (scratch / "parent-change.txt").read_text().splitlines()
    ]
    if encoded != expected:
        raise ValueError("The Lean parent correction differs from the replay")
    print("All five changed-parent Lean tables match the replay.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--compiler", default="g++")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--upper-only", action="store_true")
    group.add_argument(
        "--from-scratch", action="store_true", help="regenerate the reference band"
    )
    group.add_argument(
        "--reuse-base", action="store_true", help="reuse the pinned lower certificate"
    )
    args = parser.parse_args()
    with (
        tempfile.TemporaryDirectory() as work,
        zipfile.ZipFile(HERE / "computation.zip") as archive,
    ):
        scratch = Path(work)
        archive.extractall(scratch)
        (scratch / "base").mkdir()
        for name in ("proof.zip", "kgverify.zip"):
            shutil.copyfile(
                HERE.parent / "certificate-k3-1202" / name, scratch / "base" / name
            )
        options = list(sys.argv[1:])
        if not args.upper_only:
            options.extend(["--export-parent-tables", str(scratch / "tables")])
        subprocess.run(
            [sys.executable, "-B", scratch / "verify.py", *options],
            cwd=scratch,
            check=True,
        )
        if not args.upper_only:
            match_lean(scratch)


if __name__ == "__main__":
    main()
