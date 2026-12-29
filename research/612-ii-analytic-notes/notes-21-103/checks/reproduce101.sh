#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort PairArc HalfCore LargeCounter DeltaTax ReedPair ReedCycle ReedBuild ReedPlain ReedTwo ReedThree ReedFour ReedLow ReedLaw ReedDirect ReedAt24 ReedAt26 ReedAt28 ReedAt31 ReedAt31short ReedLawFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit101.lean > "$tmp/axioms.txt"
python3 controls101.py > "$tmp/examples.txt"
diff -u audit101.txt "$tmp/axioms.txt"
diff -u examples101.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
