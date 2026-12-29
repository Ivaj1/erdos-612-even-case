#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore BoxForms BoxGrow LargeCounter BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LaneRun LaneJoin GulfJoin GulfShort GulfSmall GulfRamp GulfArm GulfData GulfSeal GulfBudget GulfWide GulfMid PairData PairBox PairArc PairRank PairPeriod PairScore GulfFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit77.lean > "$tmp/axioms.txt"
python3 controls77.py > "$tmp/examples.txt"
diff -u audit77.txt "$tmp/axioms.txt"
diff -u examples77.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
