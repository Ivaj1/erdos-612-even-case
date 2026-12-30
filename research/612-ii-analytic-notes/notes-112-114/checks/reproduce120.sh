#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan LargePort HalfCore LargeCounter ElmTrack ElmLink ElmEnds ElmLift ElmShift ElmMid ElmSix ElmMidFive ElmMidSeven ElmMidEight ElmMidNine ElmFiveFlat ElmFiveRise ElmFiveDown ElmFiveLast ElmSevenFlat ElmSevenBend ElmEight ElmNine ElmAll
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit120.lean > "$tmp/axioms.txt"
python3 controls120.py > "$tmp/examples.txt"
diff -u audit120.txt "$tmp/axioms.txt"
diff -u examples120.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
