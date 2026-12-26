#!/usr/bin/env bash
# Run from lean/ after build-v19.sh. Split heavy data from theory.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay() {
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
}
case "${1:-all}" in data|mini|credit|bridge|theory|all) ;; *) echo "Use data, mini, credit, bridge, theory or all" >&2; exit 2 ;; esac
if [[ ${1:-all} =~ ^(data|all)$ ]]; then
    replay Odd.AtlasCode Odd.AtlasEdges Odd.AtlasRowsEight Odd.AtlasRowsNine Odd.AtlasRowsMiddle Odd.AtlasBoundEight Odd.AtlasBoundNine Odd.AtlasBoundMiddle
fi
if [[ ${1:-all} =~ ^(mini|all)$ ]]; then
    replay Odd.AtlasMiniSix Odd.AtlasMiniSeven Odd.AtlasMiniOct
fi
if [[ ${1:-all} =~ ^(credit|all)$ ]]; then
    replay Odd.AtlasC24 Odd.AtlasC28
    replay Odd.AtlasC30 Odd.AtlasC29 Odd.AtlasC25
    replay Odd.AtlasC27 Odd.AtlasC26
    replay Odd.AtlasC33 Odd.AtlasC32 Odd.AtlasC31
fi
if [[ ${1:-all} =~ ^(bridge|all)$ ]]; then
    replay Odd.AtlasJump Odd.AtlasWide Odd.AtlasSeven Odd.AtlasQuery OddAtlas
fi
if [[ ${1:-all} =~ ^(theory|all)$ ]]; then
    modules=()
    for f in Odd/Atlas[A-Z]*.lean; do
        case "$f" in Odd/AtlasCode.lean|Odd/AtlasEdges.lean|Odd/AtlasRows*.lean|Odd/AtlasBound*.lean|Odd/AtlasMiniSix.lean|Odd/AtlasMiniSeven.lean|Odd/AtlasMiniOct.lean|Odd/AtlasC[0-9]*.lean|Odd/AtlasJump.lean|Odd/AtlasWide.lean|Odd/AtlasSeven.lean|Odd/AtlasQuery.lean) continue;; esac
        path=${f%.lean}
        modules+=("${path//\//.}")
    done
    replay "${modules[@]}"
fi
echo 'Exit status 0'
