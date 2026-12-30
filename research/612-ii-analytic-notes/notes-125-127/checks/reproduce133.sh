#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in SpruceFold SpruceTransfer SpruceOffset SprucePrice SpruceGain SpruceNine
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit133.lean > "$tmp/axioms.txt"
python3 controls133.py > "$tmp/examples.txt"
diff -u audit133.txt "$tmp/axioms.txt"
diff -u examples133.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
