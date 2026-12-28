#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Alternating Guard Remove Flow Arc Circle Length Wide ExactCut Angular OpenNine Bridge Critical
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit7.lean > "$tmp/axioms.txt"
python3 controls7.py > "$tmp/examples.txt"
diff -u audit7.txt "$tmp/axioms.txt"
diff -u examples7.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
