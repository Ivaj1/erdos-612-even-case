#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort PairArc HalfCore LargeCounter DeltaTax DeltaThird DeltaShort DeltaThree BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LaneRun LaneJoin GulfJoin DeltaPair DeltaArm DeltaData DeltaCost DeltaTail DeltaScale DeltaLow DeltaMid DeltaHigh DeltaFinal DeltaTwin DeltaIsland DeltaFour DeltaFive DeltaSix DeltaSeven DeltaEight DeltaNine DeltaTen DeltaEleven DeltaTwelve DeltaThirteen DeltaFourteen DeltaFifteen DeltaGlobal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit88.lean > "$tmp/axioms.txt"
python3 controls88.py > "$tmp/examples.txt"
diff -u audit88.txt "$tmp/axioms.txt"
diff -u examples88.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
