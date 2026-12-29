#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore BendBounds BendRed BendFar BendRoof BendTent BendRise BendUp BendPrice BendShape BendEdge BendLedger BendCycle BendFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit55.lean > "$tmp/axioms.txt"
python3 controls55.py > "$tmp/examples.txt"
diff -u audit55.txt "$tmp/axioms.txt"
diff -u examples55.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
