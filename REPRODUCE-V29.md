# Reproducing the v29 proof for Erdős 612(ii)

## Checkouts and inputs

Use Bash, Python 3.10+ with assertions enabled, C++17, Lean 4.37.1, and the pinned Mathlib tree. In the following commands let `ART` be an absolute path to the private delivery files. The bundle contains the commits after public v27. It includes a content reconstruction of the v28 additions and the v29 history. The original v28 commit was `5b54d9cdf003e3c4e81c28d6308b4afb6de5196d`. The reconstructed base is `5ddc1b5d4fd3fa4424fbff7c05399e8edab9b170`. These hashes differ because the latter applies the saved changes on the public v27 parent.

~~~sh
git clone https://github.com/Ivaj1/erdos-612-even-case.git
cd erdos-612-even-case
git switch --detach a4310f4e8b5a209ae6aafdbbe091818156447e54
sha256sum -c SHA256SUMS-v27
# Only the full historical build needs the following download.
python3 fetch-v27.py --install
git bundle verify "$ART/erdos-612-ii-v29.bundle"
git fetch "$ART/erdos-612-ii-v29.bundle" refs/heads/research/612-ii-v29-recovery
git switch --detach FETCH_HEAD
cd lean
lake exe cache get
~~~

The single combined patch `gzip -dc "$ART/erdos-612-ii-v29-desde-v27.patch.gz" | git apply --index` at the repository root after the v27 checks gives the same files as the three bundle commands. For the existing private v28 source, apply only `gzip -dc "$ART/erdos-612-ii-v29.patch.gz" | git apply --index`. No existing tracked file changes in v29. The v28 patch recovered from Library has SHA-256 `a3bfa093eccbe87009e0a695e3a1726c3be637c187fbb2891d351a6f46adae39`. The v27 checksums apply to the original public tree.

### Full integration

From `lean/` in a clean tree containing the v27 download, use

~~~sh
export LEAN_NUM_THREADS=1
bash tools/odd/build-v29.sh --fresh
bash tools/odd/replay-v29.sh
~~~

The fresh mode refuses prior project oleans. It runs the v28 preparation chain on the clean tree. If v28 was built already with the correct historical inputs, use `bash tools/odd/build-v29.sh --resume`. For a fully prepared tree, use `bash tools/odd/build-v29.sh`. An unqualified `lake build` does not request the classification. The final explicit commands are

~~~sh
python3 tools/odd/keel/inputs.py
python3 tools/odd/keel/query.py --check
python3 tools/odd/keel/validate.py
LEAN_NUM_THREADS=1 lake build Odd.KeelFinish
lake env lean OddKeelTests.lean > .lake/keel-tests.txt
python3 tools/odd/keel/validate.py --global-audit .lake/keel-tests.txt
~~~

[OddKeelTests](lean/OddKeelTests.lean) checks the statement and the actual graph conclusions, including $(46,8),(85,8),(42,9),(192,9),(208,9),(455,9)$, a negative at $(10,10)$ and a positive at $(10,11)$. It includes `#print axioms` of `E612.Odd.Keel.original`. The replay script covers the interfaces and the joining proofs. Its optional `--all` also repeats the expensive reductions in the 143 data modules. The full combined run is outstanding in the recovery environment.

### Isolated verification of the 333 additional graph cases

From `lean/` on a separate clean checkout after `lake exe cache get`, the following route needs no historical binary download.

~~~sh
bash tools/odd/build-v29.sh --new-only
bash tools/odd/replay-v29.sh --isolated
python3 tools/odd/keel/interface.py
~~~

This checks the graph theorem `E612.Odd.Keel.completed`. The last command tests the type of the final composition **as a function of the v28 theorem**. It checks neither the v28 proof nor the unconditional global theorem. Its declarations are isolated from Lake's regular build. Use the full integration commands above for those.

[slim.py](lean/tools/odd/keel/slim.py) gives Lean a separate output directory, excluding Lake's project oleans. The generic part of `SlabLeaders` is taken through the end of the original namespace. Two trailing historical catalog corollaries are omitted and the import is narrowed to `SlabPeaks`. [grouped.py](lean/tools/odd/keel/grouped.py) puts 89 generic Lean sources in dependency order in sections. The low-rank proof and joins are grouped similarly. They are elaborated and kernel checked, with no stubs for historical theorems. The graph proof imports the data modules themselves. The isolated checker invokes `lean -o` and `leanchecker` with an isolated search path. Its working files live under `.lake/keel-slim`. The recovery run checked independent streams in batches and then invoked `bash tools/odd/build-v29.sh --audit-new` to check hashes, coverage, graph joins, and the audit. This last mode is only for a known matching set of freshly compiled isolated objects. The clean `--new-only` path processes streams serially for smaller machines.

### Data and resource limits

The [complete binary manifest](lean/tools/odd/keel/binary-inputs.csv) lists paths, lengths, digests, storage and consumers. It covers 277 direct inputs totalling 2,763,938,083 bytes and two tracked upstream reserves totalling 19,474,408 bytes. Of the direct inputs, the 134 inherited ones total 1,412,535,478 bytes. Their records in the isolated check match the v28 manifest exactly. The full mode rehashes their actual bytes.

The 143 new streams total 1,351,402,605 bytes. They are entirely regenerable. The 39 low streams take 14,371,568 bytes, the 51 middle streams 113,216,857, and the 53 high streams 1,223,814,180. The largest new file is 40,791,320 bytes. No new binary payload needs distribution. From `lean/`, `bash tools/odd/build-v29.sh --prepare` generates only the new streams and verifies their digests and the query. To generate selected examples use

~~~sh
python3 tools/odd/keel/low.py --prepare 42 80
python3 tools/odd/keel/blocks.py 117 238 453
~~~

Changed inputs can leave stale oleans because Lake does not track these file reads. The generators reject a conflicting file. Keep the original evidence and build in a new worktree with fresh project outputs whenever the binary bytes change. Do not copy .oleans or an old isolated directory into it. Pinned dependency caches can be shared. No proof relies on the correctness of the C++ witness search.

[Measurements](out/odd-v29/profile.txt) and the [per-stream record](lean/tools/odd/keel/verified.csv) refer to the recovery run. Use one stream at a time with limited RAM. The isolated route fit in a 20 GiB cloud volume with about 10 GiB RAM. For a combined build reserve at least 40 GiB free and preferably 16 GiB RAM or more. This is a planning allowance. A clean combined build was not measured.

### Query

~~~sh
python3 tools/odd/keel/query.py 42 9
python3 tools/odd/keel/query.py 455 --d 12276
python3 tools/odd/keel/query.py 10 10
python3 tools/odd/keel/query.py 10 11
~~~

The query validates admissibility and retains both values of the nonmonotone example. The [catalog](out/odd-v29/catalog.json) specifies the changes to the v23 evidence bits. It stores the name of the new graph theorem separately from the full integration target.
