#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle MyrtleSetup MyrtleSmall AspenWall AspenEdge AspenRegion AspenViews AspenInsert AspenProfile AspenIntegral AspenEnvelope AspenTravel AspenForward AspenCross AspenTrade AspenTotal AspenScan AspenProject AspenShadow AspenPlanks AspenSort AspenArea AspenExact AspenEight
do
    lean -j1 -s131072 -o "$tmp/$name.olean" "$name.lean"
done
lean Audit134.lean > "$tmp/axioms.txt"
python3 controls134.py > "$tmp/examples.txt"
diff -u audit134.txt "$tmp/axioms.txt"
diff -u examples134.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
