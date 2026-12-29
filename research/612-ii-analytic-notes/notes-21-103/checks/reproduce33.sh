#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter LargePort LargeData LargeCap LargeSide LargeCore LargeCycle LargeMinor LargeFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit33.lean > "$tmp/axioms.txt"
python3 controls33.py > "$tmp/examples.txt"
diff -u audit33.txt "$tmp/axioms.txt"
diff -u examples33.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
