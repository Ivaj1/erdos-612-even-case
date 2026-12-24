#!/usr/bin/env bash
# Optional low-concurrency path from lean/ on a fresh checkout.
# Keep the largest independent table checks out of the same Lake invocation.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake build Classification
lake build Odd.Small Odd.Exact
lake build Odd.Window Odd.Quick
for file in Odd/Data*.lean Odd/K*Gap.lean Odd/K*Negative.lean; do
    mod=${file%.lean}
    lake build "${mod//\//.}"
done
lake build OddClassification
for mod in Atlas GridSmall GridData FourPart0 FourPart1 FourPart2 FivePart0 FivePart1 FivePart2; do
    lake build "Odd.$mod"
done
lake build
lake env lean OddTests.lean
lake env lean OddFurtherTests.lean
