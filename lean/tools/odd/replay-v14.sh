#!/usr/bin/env bash
# Run in lean/ following the build. For the staged alternative see PART-II-V14.md.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay(){
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
    echo 'Exit status 0'
}
case "${1:-}" in
    ""|--small|--base|--final) ;;
    *) echo "Usage $0 [--small|--base|--final]" >&2; exit 2 ;;
esac
if [[ $# -eq 0 ]]; then
    for tag in T9 T8 V9 V8; do
        for file in Odd/Weave"$tag"Data.lean Odd/Weave"$tag"[AB]*.lean Odd/Weave"$tag"Table.lean; do
            module=${file%.lean}
            replay "${module/\//.}"
        done
    done
fi
if [[ ${1:-} != --final ]]; then
    replay Odd.Vary{Edge,Line,Claim,Test,Floor,Plans}
    replay Odd.Weave{Load,Core,Cross,Segment,Flex,Fixed,Pack,Discount,Geometry,Tree,Rows,Spend,Transfer,Link,Lower,Heights,Vertex9,Bound,Eight}
fi
if [[ ${1:-} != --base ]]; then
    replay Odd.Weave{Prices,Interval8,Interval9,Intervals,Covered,Inventory,Query} OddWeave
fi
