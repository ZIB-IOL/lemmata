Reproducing the order-three bound with 1,202 rows

The final exact classical value is 3851709641415792. The rational vector
payoff divided by this value is greater than 1.4406341981605324897358640445.

From the Lemmata repository root, using Python 3.11 or later, a C++17
compiler and OpenMP, run

    python3 -B docs/grothendieck-lower-bounds/certificate-k3-1202/reproduce.py

This compares every entry of the five native Lean tables with the proof
archive, checks its manifest, and replays the integer computations. To
regenerate the reference list from the 81-row base, add --from-scratch.
The file verification.txt records a successful four-thread default replay.
The default reuses the supplied 983450 records. Both modes check the
complementary bound of 3851709641136501 and the full high-region maximum.
For a standalone run, extract proof.zip and run python3 -B check.py --threads 4.
The Lemmata entry explains both regions and the split: https://lemmata.iol.berlin/html/2611.00009.

The independent Rust implementation and its original instructions are in
kgverify.zip. The updated independent logs for the two final matrices are in
kgverify-addendum-601.zip. To reproduce the independent high-region pass,
start in this certificate directory and use a temporary working directory
for the extracted files. The following commands use unzip and a Rust compiler.

    here=$PWD
    work=$(mktemp -d)
    cd "$work"
    unzip -q "$here/kgverify.zip"
    (cd kgverify && sh build.sh)
    unzip -q "$here/proof.zip" validation/band.bin charged/matrix.txt witness/matrix.txt
    unzip -p "$here/proof.zip" previous.zip > history.zip
    unzip -p history.zip previous.zip > ancestor.zip
    unzip -p ancestor.zip parent/second/endpoint.txt > reference141.txt
    kgverify/bin/kgverify --k reference141.txt --m charged/matrix.txt --records validation/band.bin --t 639751292 --mode exhaust --threads 4 --quiet

For the parent, replace charged/matrix.txt with witness/matrix.txt. Its
high-region maximum is 1925854820707896. The high-region checks use the
supplied record list. The primary checker's from-scratch option establishes
the list coverage. The primary certificate establishes the complementary
bound. The Lean theorem takes the classical upper inequality as a hypothesis.

SHA-256

proof.zip
ca977414c9ae3982300f9d2ce062ba0f5600eb00f296dd24bbc6bbdc175e8f2a
kgverify.zip
1616e5cdd6253e1bf2ef45f6778375f9098b0d90baa4eafe08e0de045b0bb090
kgverify-addendum-601.zip
4783240095a30024704ed0fdb0bd52c0505b69c88274e77cc4c1e1cbaa742e83
