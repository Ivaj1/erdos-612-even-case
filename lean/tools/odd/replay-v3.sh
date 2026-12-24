#!/usr/bin/env bash
# Run from lean/ after building. Limit the memory used per invocation.
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose Odd.MeshSmall13 Odd.MeshSmall14 Odd.MeshSmall15
lake env leanchecker --verbose Odd.Mesh{Check,Sound,Transfer,Step,Motion,Bound,Pack,Fast,Masks,Compare,Parallel}
lake env leanchecker --verbose Odd.MeshWindow
lake env leanchecker --verbose Odd.Still{Check,Slots,Sound,Cross,Shift,Step,Average,Bound}
for name in WindowT6 PackedT7 StillT8; do
    lake env leanchecker --verbose "Odd.${name}Data"
    for file in Odd/"${name}"Part*.lean; do
        mod=${file%.lean}
        lake env leanchecker --verbose "${mod//\//.}"
    done
    lake env leanchecker --verbose "Odd.${name}Table"
done
lake env leanchecker --verbose Odd.Wide{Shift,Step,Average,Bound}
lake env leanchecker --verbose Odd.Adaptive{Core,Collect,Pack,Test,Surface,Tile,Tree,Fees,Global,Bridge}
lake env leanchecker --verbose Odd.AdaptiveVertices
for i in {0..40}; do
    lake env leanchecker --verbose "Odd.AdaptiveT9Part$i"
done
lake env leanchecker --verbose Odd.AdaptiveTable
lake env leanchecker --verbose OddInfinite
