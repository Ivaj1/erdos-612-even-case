#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore QuintBounds QuintRed QuintTent QuintUp QuintPrice QuintShape QuintEdge QuintLedger QuintCycle QuintFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit23.lean > "$tmp/axioms.txt"
python3 controls23.py > "$tmp/examples.txt"
diff -u audit23.txt "$tmp/axioms.txt"
diff -u examples23.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
