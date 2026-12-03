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
PROOF.md and ROW_SPLIT.md inside the ZIP explain each region and the split.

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
34e79a4bf3feae79528e78ccfb43ba60af11ab9084b756fc8cad35c41ac16241
kgverify.zip
6a9c0b7e3b025be4f5c430fca8fff2157fe23f174fee1e7a560629cbadb17c02
kgverify-addendum-601.zip
0ac7dbb88674c91c0a40dcfef1bace175243b6cbb1d0457fd3aa872089683399
