#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LargePort LaneRun LaneJoin BroadData BroadCap BroadSide BroadCore BroadCycle TwinData TwinLimit TwinStep TwinClose ChordLinear ChordPower ChordExpr ChordTest ChordArm ChordLink ChordRows ChordResidue ChordCoefficients ChordSolution
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit58.lean > "$tmp/axioms.txt"
python3 controls58.py > "$tmp/examples.txt"
diff -u audit58.txt "$tmp/axioms.txt"
diff -u examples58.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
