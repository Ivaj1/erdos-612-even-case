#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort PairArc HalfCore LargeCounter DeltaTax ReedPair ReedCycle ReedBuild ReedPlain ReedTwo ReedThree ReedFour ReedLow ReedLaw ReedDirect ReedAt24 ReedAt26 ReedAt28 ReedAt31 ReedAt31short ReedLawFinal ReedAt23 ReedAt25 ReedEnd LoomPath LoomGate LoomTrim LoomR4T17 LoomR5T15 LoomR6T15 LoomAll
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit102.lean > "$tmp/axioms.txt"
python3 controls102.py > "$tmp/examples.txt"
diff -u audit102.txt "$tmp/axioms.txt"
diff -u examples102.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
