#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in LargeScan HalfCore LargeCounter BriarSix BriarPath BriarBank BriarCuts BriarShape BriarDrift BriarFrame BriarBound BriarPressure SpruceLaw SprucePush SpruceHalt SpruceCycle SpruceSites SpruceDual SprucePrice SpruceExample WillowSlope WillowEdge WillowSpan WillowCross WillowDomain WillowFinal WillowFlow WillowDrop WillowRestore WillowPass WillowExact WillowPrice WillowApply WillowRun WillowTail WillowJoin
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit117.lean > "$tmp/axioms.txt"
python3 controls117.py > "$tmp/examples.txt"
diff -u audit117.txt "$tmp/axioms.txt"
diff -u examples117.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
