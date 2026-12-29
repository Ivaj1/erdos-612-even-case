#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LargePort LaneRun LaneJoin SecondArmCuts SecondArmRun1 SecondArmRun2 SecondArmRun3 SecondArmRun4 SecondArmRun5 SecondArmEnd
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit51.lean > "$tmp/axioms.txt"
python3 controls51.py > "$tmp/examples.txt"
diff -u audit51.txt "$tmp/axioms.txt"
diff -u examples51.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
