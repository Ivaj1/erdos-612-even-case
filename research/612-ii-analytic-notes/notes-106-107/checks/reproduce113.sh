#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose QuoinAlternate QuoinTest CedarPort CedarTie CedarOrder CedarTile CedarRoute CedarPrice CedarCycle CedarBank BeachLift BirchLoad BirchGap BirchShift BirchCoin BirchCircle BirchEquiv BirchSlots BirchRound BirchPrice BirchSpan BirchMean BirchTrim BirchSave BriarSix BriarPath BriarBank BriarCuts BriarShape BriarDrift BriarFrame BriarBound BriarPressure BriarFlux BriarTax BriarLimits BriarSpace BriarEconomy BriarFinal BirchPack CedarJoin CedarOffer CedarFlat BoxForms BoxGrow BoxFill BoxBands BoxShape BoxMid BoxRank BoxSeven BoxArcs BoxCases BoxSurgery BoxPorts LaneRun LaneJoin FirToll FirSeries FirForms FirPick FirPay FirCash4 FirCash8 FirCash12 FirTen CedarFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit113.lean > "$tmp/axioms.txt"
python3 controls113.py > "$tmp/examples.txt"
diff -u audit113.txt "$tmp/axioms.txt"
diff -u examples113.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
