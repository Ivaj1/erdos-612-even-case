#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum HalfCore WaterQuad WaterIn WaterSum TideStart TideCurve TideBounds TidePlate TideDrop TideWhite TideRest TideRise TideCycle TideList TideSeven TideLimit
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit66.lean > "$tmp/axioms.txt"
python3 controls66.py > "$tmp/examples.txt"
diff -u audit66.txt "$tmp/axioms.txt"
diff -u examples66.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
