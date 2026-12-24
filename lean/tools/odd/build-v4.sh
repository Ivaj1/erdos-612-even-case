#!/usr/bin/env bash
# Serialize the large proof files on machines with limited memory.
# Run from lean/ after fetching the mathlib cache.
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
if [[ ${1:-} != --from-v3 ]]; then
    build Classification
    build Odd.Small Odd.Exact
    build Odd.Window Odd.Quick
    parts Odd/Data*.lean Odd/K*Gap.lean Odd/K*Negative.lean
    build OddClassification
    parts Odd/{Atlas,GridSmall,GridData,FourPart{0..2},FivePart{0..2}}.lean
    build OddFurther
    parts Odd/{MeshSmall{13..15},MeshWindow,StillBound,StillSlots}.lean
    for name in WindowT6 PackedT7 StillT8; do
        parts Odd/"${name}"Data.lean Odd/"${name}"Part*.lean Odd/"${name}"Table.lean
    done
    build Odd.WideBound Odd.AdaptiveBridge Odd.AdaptiveVertices
    parts Odd/AdaptiveT9Part*.lean
    build OddInfinite
fi
build Odd.PulseBridge
for name in PulseT8 PulseT9 Ramp PathCode; do
    parts Odd/"${name}"Part*.lean
    build "Odd.${name}Table"
done
build Odd.PulseEight Odd.PulseNine Odd.PathSound Odd.RampSound Odd.Short
build Odd.Strip
build Odd.Bottleneck Odd.Bands
lake build
