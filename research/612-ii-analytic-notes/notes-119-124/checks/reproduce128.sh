#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore BoxForms BoxGrow LargeCounter BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LaneRun LaneJoin QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose QuoinAlternate QuoinTest BeachLift BirchLoad BirchGap FirToll FirSeries LindenExact LindenTurn LindenDozenRule LindenDozenFront LindenDozenMiddle LindenDozenBack LindenPairRule LindenPairFront LindenPairMiddle LindenPairBack LindenDozenClose LindenPairClose LindenLift
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit128.lean > "$tmp/axioms.txt"
python3 controls128.py > "$tmp/examples.txt"
diff -u audit128.txt "$tmp/axioms.txt"
diff -u examples128.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
