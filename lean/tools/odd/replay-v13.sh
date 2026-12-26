#!/usr/bin/env bash
# In lean/ after lake build. Each independent proof block can be replayed
# in its own process. The --small option skips the data blocks.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay(){
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
    echo 'Exit status 0'
}
case "${1:-}" in
    ""|--small|--base|--final) ;;
    *) echo "Usage: $0 [--small|--base|--final]" >&2; exit 2 ;;
esac
if [[ $# -eq 0 ]]; then
    for t in 9 8; do
        for file in Odd/PrismT"$t"Part*.lean Odd/PrismT"$t"Table.lean; do
            module=${file%.lean}
            replay "${module/\//.}"
        done
    done
fi
if [[ ${1:-} != --final ]]; then
    replay Odd.Prism{Core,Pack,Window,Tile,Tree,Fees,Bridge,Edge,Line,Claim,Link,Plans,Balance,Split,Adjusted,Skew,Obstacle} Odd.PrismT{8,9}Vertices
fi
if [[ ${1:-} != --base ]]; then
    replay Odd.PrismIntervals Odd.PrismReach Odd.PrismInventory Odd.PrismQuery OddPrism
fi
