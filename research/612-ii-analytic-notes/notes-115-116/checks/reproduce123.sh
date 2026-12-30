#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate AshMirror AshEither AshTwo AshDouble AshLoops AshEnds AshNet AshLeast AshHit AshBridge AshCap AshLedger AshPrice AshClosure AshRim AshSix AshTypes AshAssign AshTrail AshGlobal AshTight AshOuter AshShare AshDemand AshClosureLaw OakRun OakCash OakJoin OakTransfer OakString OakEnds OakScore OakDivide OakLast OakMargin OakCredit OakWhole OakFloor OakExplicit
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit123.lean > "$tmp/axioms.txt"
python3 controls123.py > "$tmp/examples.txt"
diff -u audit123.txt "$tmp/axioms.txt"
diff -u examples123.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
