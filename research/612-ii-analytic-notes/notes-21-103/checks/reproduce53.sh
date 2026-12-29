#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LargePort LaneRun LaneJoin BowLinear BowPower BowExpr BowTest BowArm BowLink BowRows BowResidue BowCoefficients BowSolution
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit53.lean > "$tmp/axioms.txt"
python3 controls53.py > "$tmp/examples.txt"
diff -u audit53.txt "$tmp/axioms.txt"
diff -u examples53.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
