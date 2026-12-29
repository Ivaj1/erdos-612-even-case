#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose QuoinAlternate QuoinTest Seams ContactRuns Mixed Bands Envelope Endpoint Directional Charges Ledger Cycle ArcPrice Residues Gaps PeriodBound AscentLaw AscentRates AscentPath AscentLoop AscentMean AscentWing AscentOne AscentAccount AscentTwo AscentFinal AscentOpen AscentSteps AscentPrice AscentMixed AscentMix PairArc ObliqueWord ObliquePad ObliqueAxis ObliqueLink ObliqueCharge ObliqueLadder ObliqueEnd CantLeg CantBridge CantStrip CantRange CantBook CantSteps CantRise CantMain
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit110.lean > "$tmp/axioms.txt"
python3 controls110.py > "$tmp/examples.txt"
diff -u audit110.txt "$tmp/axioms.txt"
diff -u examples110.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
