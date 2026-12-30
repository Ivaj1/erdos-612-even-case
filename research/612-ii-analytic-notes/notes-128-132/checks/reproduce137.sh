#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
set -eu
export LEAN_PATH="$tmp"
for n in LargeScan LargePort HalfCore BoxForms BoxGrow LargeCounter BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LaneRun LaneJoin MarshAxis MarshRun MarshPick
do
    lean -o "$tmp/$n.olean" "$n.lean"
done
printf '%s\n' 1 2 5 8 11 14 17 19 | xargs -P3 -n1 sh -ec '
  for stem in MarshFees MarshLegs
  do
    name="$stem$1"
    lean -o "$LEAN_PATH/$name.olean" "$name.lean"
  done' verify
lean -o "$tmp/MarshWhole.olean" MarshWhole.lean
lean Audit137.lean > "$tmp/axioms.txt"
python3 controls137.py > "$tmp/examples.txt"
diff -u audit137.txt "$tmp/axioms.txt"
diff -u examples137.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
