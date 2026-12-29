#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore EightBase EightPrice EightShape EightEdge EightLedger EightCycle EightFinal EightDir EightRange EightAngles EightIncome EightGain EightPlace EightBalance EightLoss EightZero EightPieces EightJoin
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit42.lean > "$tmp/axioms.txt"
python3 controls42.py > "$tmp/examples.txt"
diff -u audit42.txt "$tmp/axioms.txt"
diff -u examples42.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
