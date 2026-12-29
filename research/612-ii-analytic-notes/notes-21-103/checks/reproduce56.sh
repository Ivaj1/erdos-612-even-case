#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HalfCore NinthBase NinthPrice NinthShape NinthEdge NinthLedger NinthCycle NinthFinal NinthDir NinthRange NinthAngles NinthIncome NinthGain NinthPlace NinthBalance NinthLoss NinthZero NinthPieces NinthJoin
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit56.lean > "$tmp/axioms.txt"
python3 controls56.py > "$tmp/examples.txt"
diff -u audit56.txt "$tmp/axioms.txt"
diff -u examples56.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
