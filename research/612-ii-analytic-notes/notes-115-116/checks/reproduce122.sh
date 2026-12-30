#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter QuoinArc QuoinCap QuoinBudget QuoinEnvelope QuoinLine QuoinGate AshMirror AshEither AshTwo AshDouble AshLoops AshEnds AshNet AshLeast AshHit AshBridge AshCap AshLedger AshPrice AshClosure AshRim AshSix AshTypes AshAssign AshTrail AshGlobal AshTight AshOuter AshShare AshDemand AshClosureLaw AshExamples AshTrack AshPaths AshTwelve
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
python3 controls122.py --paths > "$tmp/tracks"
sed -n '/^def L11I /,/^end E612.Ash/p' AshPaths.lean | sed '$d' > "$tmp/body"
diff -u "$tmp/body" "$tmp/tracks"
lean Audit122.lean > "$tmp/axioms.txt"
python3 controls122.py > "$tmp/examples.txt"
diff -u audit122.txt "$tmp/axioms.txt"
diff -u examples122.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
