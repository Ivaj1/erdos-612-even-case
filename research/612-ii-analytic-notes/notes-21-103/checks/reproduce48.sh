#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore OctetBase OctetPrice OctetShape OctetEdge OctetLedger OctetCycle OctetFinal OctetDir OctetRange OctetAngles OctetIncome OctetGain OctetPlace OctetBalance OctetLoss OctetZero OctetPieces OctetJoin
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit48.lean > "$tmp/axioms.txt"
python3 controls48.py > "$tmp/examples.txt"
diff -u audit48.txt "$tmp/axioms.txt"
diff -u examples48.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
