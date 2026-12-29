#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose QuoinAlternate QuoinTest BeachLift BirchLoad BirchGap BirchShift BirchCoin BirchCircle BirchEquiv BirchSlots BirchRound BirchPrice BirchSpan BirchMean BirchTrim BirchSave BriarSix BriarPath BriarBank BriarCuts BriarShape BriarDrift BriarFrame BriarBound BriarPressure BriarFlux BriarTax BriarLimits BriarSpace BriarEconomy BriarFinal BirchPack
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit112.lean > "$tmp/axioms.txt"
python3 controls112.py > "$tmp/examples.txt"
diff -u audit112.txt "$tmp/axioms.txt"
diff -u examples112.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
