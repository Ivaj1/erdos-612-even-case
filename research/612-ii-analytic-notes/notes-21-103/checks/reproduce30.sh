#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore HexBounds HexCurve HexSlope HexGain HexFines HexTent HexFaces HexUp HexStep HexPrice HexShape HexEdge HexLedger HexCycle HexFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit30.lean > "$tmp/axioms.txt"
python3 controls30.py > "$tmp/examples.txt"
diff -u audit30.txt "$tmp/axioms.txt"
diff -u examples30.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
