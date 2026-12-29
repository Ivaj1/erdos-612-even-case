#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore DockBounds DockCurve DockCover DockGain DockMixed DockRed DockUp DockStep DockPrice DockSlope DockShape DockNormal DockEdge DockLedger DockCycle DockFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit61.lean > "$tmp/axioms.txt"
python3 controls61.py > "$tmp/examples.txt"
diff -u audit61.txt "$tmp/axioms.txt"
diff -u examples61.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
