#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore SevenBounds SevenRed SevenRoof SevenTent SevenRise SevenUp SevenPrice SevenShape SevenEdge SevenLedger SevenCycle SevenFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit29.lean > "$tmp/axioms.txt"
python3 controls29.py > "$tmp/examples.txt"
diff -u audit29.txt "$tmp/axioms.txt"
diff -u examples29.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
