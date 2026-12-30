#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose AlderMass AlderDrift AlderSlope AlderQuiet AlderBudget AlderRadius AlderSlots AlderEquiv AlderRows AlderBand AlderCircle AlderBarrier AlderLimit SprigRows SprigBand SprigCircle SprigWave SprigBarrier SprigLimit SprigPrice SprigExpense SprigRibbon
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit121.lean > "$tmp/axioms.txt"
python3 controls121.py > "$tmp/examples.txt"
diff -u audit121.txt "$tmp/axioms.txt"
diff -u examples121.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
