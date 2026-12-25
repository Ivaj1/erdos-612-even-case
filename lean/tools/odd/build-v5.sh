#!/usr/bin/env bash
# Use --from-v4 for a tree with the previous build already in the cache.
set -euo pipefail
export LEAN_NUM_THREADS=1
build() {
    lake --log-level=error build "$@"
}
parts() {
    for file in "$@"; do
        mod=${file%.lean}
        build "${mod//\//.}"
    done
}
if [[ ${1:-} != --from-v4 ]]; then
    # The last command in build-v4 is the default build. Restrict that
    # command to the v4 entry point until the v5 parts are cached.
    sed 's/^lake build$/build OddReduced/' tools/odd/build-v4.sh | bash
fi
build Odd.PaletteTest
build Odd.RibbonTable Odd.DirectCheck Odd.FourLoad Odd.Larger
parts Odd/SixteenT{5..9}.lean Odd/Exceptional{13,14,15}.lean Odd/FourDirect{16,25,31,36}.lean
build Odd.Upper Odd.HalfEdge
for t in 4 5 6 7; do
    parts Odd/HalfT"${t}"Data.lean Odd/HalfT"${t}"Part*.lean Odd/HalfT"${t}"Table.lean
done
build Odd.HalfT6Reach
build Odd.HalfT5Edge Odd.HalfT6Edge Odd.HalfT7Edge
build Odd.JointBridge
for t in 8 9; do
    parts Odd/JointT"${t}"Vertices.lean Odd/JointT"${t}"Part*.lean Odd/JointT"${t}"Table.lean
done
build Odd.JointEight Odd.JointNine Odd.JointLimits
build OddProgress
lake build
