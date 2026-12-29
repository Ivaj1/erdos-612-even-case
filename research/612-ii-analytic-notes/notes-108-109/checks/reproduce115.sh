#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate QuoinClose QuoinAlternate QuoinTest CedarPort CedarTie CedarOrder CedarTile CedarRoute CedarPrice CedarCycle CedarBank BeachLift BirchLoad BirchGap BirchShift BirchCoin BirchCircle BirchEquiv BirchSlots BirchRound BirchPrice BirchSpan BirchMean BirchTrim BirchSave BriarSix BriarPath BriarBank BriarCuts BriarShape BriarDrift BriarFrame BriarBound BriarPressure BriarFlux BriarTax BriarLimits BriarSpace BriarEconomy BriarFinal BirchPack CedarJoin CedarOffer CedarFlat BeachArc BeachPrice JuniperArc JuniperEnd JuniperLimit JuniperClip JuniperSafe JuniperInverse JuniperRank JuniperMove JuniperHalf JuniperTag JuniperFinal PairArc DeltaTax ReedPair ReedDirect SlateBuild SlateCross SlateReach SlateCheck SlateTests0 SlateTests1 SlateTests2 SlateSix SlateMirror SlatePrice PineBill PineClosed PineFace PineTwo PineFilter PineScan PineDoor PineBrake PineTrace
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit115.lean > "$tmp/axioms.txt"
python3 controls115.py > "$tmp/examples.txt"
diff -u audit115.txt "$tmp/axioms.txt"
diff -u examples115.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
