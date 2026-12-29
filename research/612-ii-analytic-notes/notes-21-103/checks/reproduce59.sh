#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LargePort LaneRun LaneJoin CascadeCuts CascadeChoice CascadeCheck CascadeRun1 CascadeRun2 CascadeRun3 CascadeRun4 CascadeRun5 CascadeEnd
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit59.lean > "$tmp/axioms.txt"
python3 controls59.py > "$tmp/examples.txt"
diff -u audit59.txt "$tmp/axioms.txt"
diff -u examples59.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
