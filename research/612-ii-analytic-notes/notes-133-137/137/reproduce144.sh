#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in EgretSetup EgretSize EgretRoof EgretSlide EgretRise EgretFlow EgretCover EgretJoin EgretDebt
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit144.lean > "$tmp/axioms.txt"
python3 sweep144.py > "$tmp/examples.txt"
python3 controls144.py >> "$tmp/examples.txt"
diff -u audit144.txt "$tmp/axioms.txt"
diff -u examples144.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
