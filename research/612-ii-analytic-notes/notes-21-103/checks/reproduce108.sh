#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort PairArc HalfCore LargeCounter DeltaTax ReedPair ReedDirect SlateBuild SlateAt10 SlateAt11 SlateAt13 SlateAt14 SlateAt15 SlateAt16 SlateCross SlateReach SlateCheck SlateTests0 SlateTests1 SlateTests2 SlateSix SlateMirror SlatePrice SlateStay SlateGuard SlateLine SlateCover SlateCut SlateTax SlateRound SlateTie SlateAll
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit108.lean > "$tmp/axioms.txt"
python3 controls108.py > "$tmp/examples.txt"
diff -u audit108.txt "$tmp/axioms.txt"
diff -u examples108.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
