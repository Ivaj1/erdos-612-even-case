#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose QuoinAlternate QuoinTest BeachLift BeachArc BeachPrice BeachSingle BeachShort BeachFlank BeachSplit BeachTrade BeachEnergy BeachPhase BeachMedian CrestPulse CrestMoment CrestFine CrestSegment CrestMain KnollSkew KnollBend KnollLong
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit111.lean > "$tmp/axioms.txt"
python3 controls111.py > "$tmp/examples.txt"
diff -u audit111.txt "$tmp/axioms.txt"
diff -u examples111.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
