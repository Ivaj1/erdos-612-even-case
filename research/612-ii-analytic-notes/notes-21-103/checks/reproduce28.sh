#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore SixBounds SixRed SixTent SixUp SixPrice SixShape SixEdge SixLedger SixCycle SixFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit28.lean > "$tmp/axioms.txt"
python3 controls28.py > "$tmp/examples.txt"
diff -u audit28.txt "$tmp/axioms.txt"
diff -u examples28.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
