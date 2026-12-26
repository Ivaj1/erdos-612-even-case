# Reproducing Erdős 612(ii) v27

The release combines the v15–v27 source changes on public v14. Historical hashes in the reports and metadata identify Astra Max's source snapshots. Use the public release tag for checkout. The numbered reports describe the evidence available at their respective dates. The v27 graph classification uses the unchanged v26 table.

## Download and verify

Use Python 3.10+ with assertions enabled, Bash, C++17, Lean 4.37.1 and the pinned Mathlib revision. Start in a new checkout with ample space for the Lake cache and build products. The binary inputs alone require about 1.27 GB, plus temporary and archive space.

~~~sh
git clone --branch erdos-612-v27 https://github.com/Ivaj1/erdos-612-even-case.git
cd erdos-612-even-case
sha256sum -c SHA256SUMS-v27
python3 fetch-v27.py --install
cd lean
lake exe cache get
python3 tools/odd/tile/prepare.py 199 202
python3 tools/odd/wide/prepare.py
python3 tools/odd/wide/inputs.py
~~~

The [versioned input download](https://codeload.github.com/Ivaj1/erdos-612-even-case/zip/refs/tags/erdos-612-v27-inputs) is a GitHub-generated source ZIP of a separate data tag. For offline use pass `--zip PATH` to the fetch script. It concatenates numbered pieces, verifies the [eight archive hashes](lean/tools/odd/gully/extraction.json) and checks every member before installing missing generated files. Existing files must match. Omit `--install` to verify only. The outer GitHub ZIP may be recompressed. The inner ZIPs and extracted bytes are pinned.

The [full SHA-256 manifest](lean/tools/odd/wide/binary-inputs.csv) names each consumer, path and size. It covers 71 direct inputs and two tracked upstream reserves. The eight ZIPs cover the v23 inputs, including tracked credit and reserve files. Three later streams are generated locally by the two preparation commands above, with expected hashes in the full manifest. They cover ranks 199–201, 202–204 and 205–207 at multiplier nine. To regenerate everything from source instead, follow [v27](PART-II-V27.md) using the build script with `--prepare`.

## Build and cache safety

From the prepared lean directory run

~~~sh
export LEAN_NUM_THREADS=1
bash tools/odd/build-v27.sh
lake env lean OddChamberTests.lean > /tmp/odd-v27-audit.txt
python3 tools/odd/check_v27.py /tmp/odd-v27-audit.txt
bash tools/odd/replay-v27.sh
~~~

The explicit target is `lake build Odd.ChamberFinish`. It imports [Odd.WideFinish](lean/Odd/WideFinish.lean) for the graph theorem and adds seven source modules for the obstruction. The default build omits this target. Lake can reuse a stale proof when a binary read by an elaborator changes. Stop on any mismatch. Restore the pinned files in a clean checkout or move stale generated inputs aside, verify the replacement hashes, then run `bash tools/odd/build-v27.sh --fresh` and repeat the audits. That mode regenerates inputs and cleans project build products. Never rely on a warm build after a data change.

## Inspect the classification without building Lean

~~~sh
python3 tools/odd/wide/query.py --check
python3 tools/odd/wide/query.py 42 --d 1125
python3 tools/odd/wide/query.py 456 9
python3 tools/odd/chamber/check.py
node tools/odd/wide/check_ui.mjs
~~~

The final optional command uses Node 18+. The first example is external and the second has a kernel proof. The [v27 inventory](out/odd-v27/inventory.json) pins the v26 table. The 439 external results are distinct from the binary inputs used by Lean. Their witnesses are reproduced from the [individual manifest](out/odd-v23/certificates.csv) and the [block schedule](out/odd-v18/blocks.csv) using the supplied generators. The data tag does not contain the full raw external price arrays. To repeat these expensive checks from lean, use

~~~sh
python3 tools/odd/weave/reproduce.py --block 8 46 85
python3 tools/odd/weave/reproduce.py --block 9 42 192
python3 - <<'PY'
import csv, subprocess, sys
with open('../out/odd-v18/blocks.csv') as f:
    ranks = [int(x['first']) for x in csv.DictReader(f) if 208 <= int(x['first']) <= 455]
assert len(ranks) == 63
for r in ranks:
    subprocess.run([sys.executable, 'tools/odd/strip/blocks.py', '--rank', str(r)], check=True)
PY
~~~

See [v18](PART-II-V18.md) for verification costs and the integer checks. These checks do not discharge the remaining Lean hypotheses.
