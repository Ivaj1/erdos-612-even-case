#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Seams ContactRuns Endpoint Directional Mixed Bands Envelope Charges Ledger Cycle HalfCore StrictBlocks Halves Allocation Credit Tariff External ArcPrice Residues Gaps PeriodBound Memory Joint Connectors Pattern12
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit8.lean > "$tmp/axioms.txt"
python3 controls8.py > "$tmp/examples.txt"
diff -u audit8.txt "$tmp/axioms.txt"
diff -u examples8.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
