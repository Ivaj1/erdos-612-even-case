#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle ShoreBounds ShoreRed ShoreFar ShoreTrim PortageTent PortageRise PortageUp PortageFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit64.lean > "$tmp/axioms.txt"
python3 controls64.py > "$tmp/examples.txt"
diff -u audit64.txt "$tmp/axioms.txt"
diff -u examples64.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
