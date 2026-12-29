#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore StrictBlocks Halves Allocation Credit Tariff External ThreeTools Twos ThreeCosts ThreeRise ThreeCalm ThreeSquare ThreeValue ThreeShape ThreeEdge ThreeLedger ThreeCycle ThreeShort ThreeComplete QuadBounds QuadTent QuadDown QuadUp QuadPrice QuadShape QuadEdge QuadLedger QuadCycle QuadShort QuadComplete PentaBounds PentaRed PentaBox PentaTent PentaUp PentaPrice PentaMargin PentaShape PentaEdge PentaLedger PentaCycle PentaFinal MiniBounds MiniRed MiniTent MiniUp MiniPrice MiniSlope MiniShape MiniNormal MiniEdge MiniLedger MiniCycle MiniFinal TriBounds TriShape TriPrice TriNormal TriEdge TriLedger TriCycle TriFinal LowFive FirstFive
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit27.lean > "$tmp/axioms.txt"
python3 controls27.py > "$tmp/examples.txt"
diff -u audit27.txt "$tmp/axioms.txt"
diff -u examples27.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
