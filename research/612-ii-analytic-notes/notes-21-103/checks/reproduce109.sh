#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Seams ContactRuns Mixed Bands Envelope Endpoint Directional Charges Ledger Cycle HalfCore ArcPrice Residues Gaps PeriodBound AscentLaw AscentRates AscentPath AscentLoop AscentMean AscentWing AscentOne AscentAccount AscentTwo AscentFinal AscentOpen AscentSteps AscentPrice AscentMixed AscentMix LargeScan LargeCounter LargePort PairArc ObliqueWord ObliquePad ObliqueAxis ObliqueLink ObliqueCharge ObliqueLadder ObliqueEnd ObliqueFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit109.lean > "$tmp/axioms.txt"
python3 controls109.py > "$tmp/examples.txt"
diff -u audit109.txt "$tmp/axioms.txt"
diff -u examples109.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
