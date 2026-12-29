#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in HalfCore LargeScan LargeCounter BoxForms BoxGrow BoxFill TileBase TileSeam TileEnd TileDual TileMirror TileLoad TileRound TileCount TileIndex TileTight TileFinal TileChoice TileBill TilePrice
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit39.lean > "$tmp/axioms.txt"
python3 controls39.py > "$tmp/examples.txt"
diff -u audit39.txt "$tmp/axioms.txt"
diff -u examples39.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
