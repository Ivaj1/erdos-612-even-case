#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle MyrtleSetup MyrtleSmall MyrtleLine MyrtleBase MyrtleRates MyrtlePrice MyrtleLeft MyrtleRight MyrtleTransfer MyrtleCover MyrtleTotal MyrtleDebit MyrtleWall MyrtleSlide MyrtleAudit MyrtleAhead MyrtleValid MyrtleBridge MyrtleLedger MyrtleClosed MyrtleJoint
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit130.lean > "$tmp/axioms.txt"
python3 controls130.py > "$tmp/examples.txt"
diff -u audit130.txt "$tmp/axioms.txt"
diff -u examples130.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
