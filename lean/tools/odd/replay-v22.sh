#!/usr/bin/env bash
# Replay the new modules only, after building OddSlab.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay() {
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
}
case "${1:-all}" in board|small|crest|bridge|peaks|leaders|all) ;; *) echo "Use board, small, crest, bridge, peaks, leaders or all" >&2; exit 2 ;; esac
if [[ ${1:-all} =~ ^(board|all)$ ]]; then
    replay Odd.SlabCheck Odd.SlabLoad Odd.SlabData Odd.SlabWalls Odd.SlabChunk
    for q in {7..34..3}; do replay Odd.SlabQ"$q" Odd.SlabQ"$((q+1))" Odd.SlabQ"$((q+2))"; done
fi
if [[ ${1:-all} =~ ^(small|all)$ ]]; then
    for f in 42T8 38T9 44T8 40T9 43T8 39T9; do replay Odd.SlabC"$f"; done
fi
if [[ ${1:-all} =~ ^(crest|all)$ ]]; then
    replay Odd.SlabOctagon{6..4}
    replay Odd.SlabOctagon{3..0}
    replay Odd.SlabCrest{17..14}
    replay Odd.SlabCrest{13..10}
    replay Odd.SlabCrest{9..6}
    replay Odd.SlabCrest{5..2}
    replay Odd.SlabCrest{1..0}
fi
if [[ ${1:-all} =~ ^(bridge|all)$ ]]; then
    replay Odd.Slab{Range,Axis,Geometry,Size,Slope,Guard,Move,Sound,Certified} \
        Odd.Slab{Eight,OctCycle,Oct,OctagonSpec,Octagon,OctVerified} \
        Odd.Slab{Broad,Balance,Payment,Cycle,Tail,CrestSpec,Crest,Uniform,Low,Query} OddSlab
fi
if [[ ${1:-all} =~ ^(peaks|all)$ ]]; then
    replay Odd.SlabPeaks Odd.SlabCoherence
fi
if [[ ${1:-all} =~ ^(leaders|all)$ ]]; then
    replay Odd.SlabLeaders
fi
echo 'Exit status 0'
