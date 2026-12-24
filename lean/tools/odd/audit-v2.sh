#!/usr/bin/env bash
# Run from lean/ after lake build. Optionally pass --node to check the calculator.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -f "$dir/residual.ndjson"; rmdir "$dir"' EXIT
run() {
    echo '$' "$@"
    "$@"
}
for x in grid grid4 grid5 strokes; do
    run python3 "tools/odd/$x.py" --check
done
echo '$ lake env lean --run ExportResidual.lean > residual.ndjson'
lake env lean --run ExportResidual.lean > "$dir/residual.ndjson"
echo '$ python3 tools/odd/inventory.py --check --lean residual.ndjson'
python3 tools/odd/inventory.py --check --lean "$dir/residual.ndjson"
for p in "10 10" "10 11" "13 3" "13 4" "64 4" "330 108" "1024 10" "1024 --inventory" \
         "1000000000000 10" "1000000000000 418"; do
    read -r r t <<< "$p"
    run python3 tools/odd/strokes.py "$r" "$t"
done
for p in "1024 10" "1024 9" "64 4" "507 5"; do
    read -r r t <<< "$p"
    run lake env lean --run ExportResidual.lean "$r" "$t"
done
if [[ ${1:-} == --node ]]; then
    run python3 tools/odd/check_v2.py
fi
