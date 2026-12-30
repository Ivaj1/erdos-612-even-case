#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LarchGate LarchOne LarchFees LarchRise LarchBump LarchPlanes LarchCredit LarchFaces
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit140.lean > "$tmp/axioms.txt"
python3 controls140.py > "$tmp/examples.txt"
diff -u audit140.txt "$tmp/axioms.txt"
diff -u examples140.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
