#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate AshMirror AshEither AshTwo AshDouble AshLoops AshEnds AshNet AshLeast AshHit AshBridge AshCap AshLedger AshPrice AshClosure AshRim AshSix AshTypes AshAssign AshTrail AshGlobal AshTight AshOuter AshShare AshDemand AshClosureLaw OakRun OakCash OakJoin OakTransfer OakString OakEnds OakScore OakDivide OakLast OakMargin OakCredit OakWhole OakFloor OakExplicit IvyFlux IvyTouch IvyContact IvyTilt IvyAcross IvyPrice IvyCorner IvyPlate IvyDesign IvySingle IvyParity IvyReady IvyWalk IvyStep IvyRoute IvyBook IvyExtract IvyOriginal IvyCycle IvyGlobal IvyRound IvyLap IvyPhase IvyFourth IvyCenter IvyFourNine IvyFourTen IvySettle IvyFinal FernMove FernContact FernFloor FernFree FernCeil FernClip FernCross FernDrift FernField FernTrack FernLength FernRight FernDouble FernSelect FernLoop FernCycle ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle OrielSetup OrielSmall OrielLine OrielBase OrielRates OrielPrice OrielLeft OrielRight OrielTransfer OrielCover OrielTotal OrielMixed OrielAudit OrielBalance OrielObstacle
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit129.lean > "$tmp/axioms.txt"
python3 controls129.py > "$tmp/examples.txt"
diff -u audit129.txt "$tmp/axioms.txt"
diff -u examples129.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
