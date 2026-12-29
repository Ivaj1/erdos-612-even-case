#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter YewPair YewLong YewFormula YewBase YewGuard YewFlat YewThree YewFour YewFive YewAll
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit118.lean > "$tmp/axioms.txt"
python3 controls118.py > "$tmp/examples.txt"
diff -u audit118.txt "$tmp/axioms.txt"
diff -u examples118.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
