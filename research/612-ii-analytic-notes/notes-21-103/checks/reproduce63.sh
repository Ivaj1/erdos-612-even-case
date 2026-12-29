#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in MidStep HalfCore BoxForms ChannelBase ChannelSlope ChannelPoint ChannelLow ChannelOverlap ChannelCoin ChannelNose ChannelBudget ChannelWord ChannelGrid ChannelRows ChannelBuild ChannelSharp ChannelSeries ChannelBarrier ChannelLine ChannelFork ChannelDivide ChannelClose
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit63.lean > "$tmp/axioms.txt"
python3 controls63.py > "$tmp/examples.txt"
diff -u audit63.txt "$tmp/axioms.txt"
diff -u examples63.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
