#!/usr/bin/env bash
# Only v23. Run from lean/ after tools/odd/build-v23.sh.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay() {
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
}
mode=${1:-all}
case "$mode" in stripes|small|proof|result|all) ;; *) echo 'Choose stripes, small, proof, result or all' >&2; exit 2 ;; esac
if [[ $mode =~ ^(stripes|all)$ ]]; then
    replay Odd.GullyQ{8,14,35,36}
    replay Odd.GullyQ{21..34}
    replay Odd.GullyQ{15..20}
    replay Odd.GullyQ{7,9,10,11,12,13}
fi
if [[ $mode =~ ^(small|all)$ ]]; then
    replay Odd.GullyC41T9
    replay Odd.GullyC45T8
fi
if [[ $mode =~ ^(proof|all)$ ]]; then
    replay Odd.Gully{Code,Load,Pass,Data,Tile,Axis,Geometry,Projection,Move,Slope,Sound,Pages,Certified,Hull,Segments,Credit}
fi
if [[ $mode =~ ^(result|all)$ ]]; then
    replay Odd.GullyQuery OddGully Odd.GullyWords Odd.GullyFinish
    replay Odd.GullyExample
    replay Odd.GullyTrace Odd.GullyRepeat
fi
echo 'Exit status 0'
