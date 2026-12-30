#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle SorrelAudit SorrelGate SorrelAhead SorrelPast SorrelPrice SorrelAngular SorrelSpine SorrelEnds SorrelBalance SorrelBounds SorrelFloor SorrelCore SorrelTotal SorrelExample
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit131.lean > "$tmp/axioms.txt"
python3 controls131.py > "$tmp/examples.txt"
diff -u audit131.txt "$tmp/axioms.txt"
diff -u examples131.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
