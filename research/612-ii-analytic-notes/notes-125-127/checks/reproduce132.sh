#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle MyrtleSetup MyrtleSmall AlderWall AlderEdge AlderRegion AlderViews AlderInsert AlderProfile AlderIntegral AlderEnvelope AlderTravel AlderForward AlderCross AlderTrade AlderTotal AlderScan AlderProject AlderShadow AlderPlanks AlderSort AlderArea AlderExact AlderEight
do
    lean -j1 -s131072 -o "$tmp/$name.olean" "$name.lean"
done
lean Audit132.lean > "$tmp/axioms.txt"
python3 controls132.py > "$tmp/examples.txt"
diff -u audit132.txt "$tmp/axioms.txt"
diff -u examples132.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
