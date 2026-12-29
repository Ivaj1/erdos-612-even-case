#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LargePort LaneRun LaneJoin OddArmCuts OddArmRun1 OddArmRun2 OddArmRun3 OddArmRun4 OddArmEnd
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit40.lean > "$tmp/axioms.txt"
python3 controls40.py > "$tmp/examples.txt"
diff -u audit40.txt "$tmp/axioms.txt"
diff -u examples40.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
