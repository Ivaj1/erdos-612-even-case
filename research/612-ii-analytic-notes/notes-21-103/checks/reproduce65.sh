#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum InletProof
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit65.lean > "$tmp/axioms.txt"
python3 controls65.py > "$tmp/examples.txt"
diff -u audit65.txt "$tmp/axioms.txt"
diff -u examples65.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
