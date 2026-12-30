#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LoonSetup LoonSize LoonFloor LoonSlide LoonFlow LoonEnd LoonFunds LoonStart LoonPairs
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit142.lean > "$tmp/axioms.txt"
python3 controls142.py > "$tmp/examples.txt"
diff -u audit142.txt "$tmp/axioms.txt"
diff -u examples142.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
