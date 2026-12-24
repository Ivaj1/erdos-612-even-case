#!/usr/bin/env bash
# Run from lean/ after building. Pass --node to include the offline calculator.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -f "$dir/pending.ndjson"; rmdir "$dir"' EXIT
run() {
    echo '$' "$@"
    "$@"
}
run python3 tools/odd/mesh_small.py --check
run python3 tools/odd/mesh_data.py 6 8 --fast --slide 0 --check
run python3 tools/odd/mesh_data.py 7 12 --fast --slide 2 --check
run python3 tools/odd/mesh_data.py 8 20 --still --check
run python3 tools/odd/adaptive_data.py --check
echo '$ lake env lean --run ExportInfinite.lean > pending.ndjson'
lake env lean --run ExportInfinite.lean > "$dir/pending.ndjson"
echo '$ python3 tools/odd/infinite.py --lean pending.ndjson'
python3 tools/odd/infinite.py --lean "$dir/pending.ndjson"
for pair in "13 9" "379 6" "380 6" "3261 7" "3262 7" "22746249319416 8" \
            "22746249319417 8" "22746249319417 9" "22746249319417 10" \
            "553313207425536 9" "553313207425537 9" "553313207425537 10"; do
    read -r r t <<< "$pair"
    run lake env lean --run ExportInfinite.lean "$r" "$t"
done
if [[ ${1:-} == --node ]]; then
    run python3 tools/odd/check_v3.py
fi
