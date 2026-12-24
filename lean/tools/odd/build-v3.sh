#!/usr/bin/env bash
# Run from lean/ on a fresh checkout. Serialize the large kernel checks.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lake --log-level=error build Classification
lake --log-level=error build Odd.Small Odd.Exact
lake --log-level=error build Odd.Window Odd.Quick
for file in Odd/Data*.lean Odd/K*Gap.lean Odd/K*Negative.lean; do
    mod=${file%.lean}
    lake --log-level=error build "${mod//\//.}"
done
lake --log-level=error build OddClassification
for mod in Atlas GridSmall GridData FourPart{0..2} FivePart{0..2}; do
    lake --log-level=error build "Odd.$mod"
done
lake --log-level=error build OddFurther
for mod in MeshSmall{13..15} MeshWindow StillBound StillSlots; do
    lake --log-level=error build "Odd.$mod"
done
for name in WindowT6 PackedT7 StillT8; do
    lake --log-level=error build "Odd.${name}Data"
    for file in Odd/"${name}"Part*.lean; do
        mod=${file%.lean}
        lake --log-level=error build "${mod//\//.}"
    done
    lake --log-level=error build "Odd.${name}Table"
done
lake --log-level=error build Odd.WideBound Odd.AdaptiveBridge Odd.AdaptiveVertices
for i in {0..40}; do
    lake --log-level=error build "Odd.AdaptiveT9Part$i"
done
lake --log-level=error build Odd.AdaptiveTable
lake --log-level=error build
lake env lean OddFurtherTests.lean
lake env lean OddInfiniteTests.lean
