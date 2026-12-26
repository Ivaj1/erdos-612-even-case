#!/usr/bin/env bash
# Run from lean/ after build-v20.sh. Replay only the new modules.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay() {
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
}
case "${1:-all}" in data|credit|bridge|all) ;; *) echo "Use data, credit, bridge or all" >&2; exit 2 ;; esac
if [[ ${1:-all} =~ ^(data|all)$ ]]; then
    replay Odd.BeamCheck Odd.BeamSheet Odd.BeamMove Odd.BeamNine Odd.BeamEight Odd.BeamJoin Odd.BeamLargeSpec Odd.BeamLarge{0..10} Odd.BeamLarge
    replay Odd.BeamSmallSpec Odd.BeamSmall{0..3} Odd.BeamSmall Odd.BeamCertified
fi
if [[ ${1:-all} =~ ^(credit|all)$ ]]; then
    replay Odd.BeamFlex
    for r in {24..32}; do replay Odd.BeamC${r}T{8,9}; done
fi
if [[ ${1:-all} =~ ^(bridge|all)$ ]]; then
    replay Odd.BeamBarrier Odd.BeamLimit Odd.BeamDiscrete Odd.BeamSeparation Odd.BeamPack Odd.BeamLow Odd.BeamQuery OddBeam
fi
echo 'Exit status 0'
