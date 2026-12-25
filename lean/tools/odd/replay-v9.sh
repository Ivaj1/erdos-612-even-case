#!/usr/bin/env bash
# Run from lean/ after the default build. Set JOBS for parallel part replay.
set -euo pipefail
export LEAN_NUM_THREADS=1
for file in Odd/ShearT{8,9}Part*.lean; do
    m=${file%.lean}
    echo "${m/\//.}"
done | xargs -n1 -P "${JOBS:-1}" lake env leanchecker --verbose
lake env leanchecker --verbose Odd.ShearCore Odd.ShearT{8,9}{Vertices,Table}
lake env leanchecker --verbose Odd.Shear{Tile,Tree,Fees,Bridge,Edge,Line,Average,Plans,Floor,Nine,Tail,Inventory} \
  Odd.Lip{Border,Step,Plans} Odd.Loop{Energy,Pressure,Span,Lower,Upper,Filter,Barrier,Dual,Smooth} OddShear
lake env leanchecker --verbose Odd.LoopMirror Odd.LoopWalk OddMirror
echo 'Exit status 0'
