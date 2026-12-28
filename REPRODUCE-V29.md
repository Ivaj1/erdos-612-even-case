# Reproducing the v29 proof for Erdős 612(ii)

> **Historical v29 record.** The [v30 joint proof and audit](PART-II-V30.md) supersede all pending integration statements below. See the [tested entry point](PART-II-V30.md#reproduction) and [public release](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v30).

## Checkouts and inputs

Use Bash, Python 3.10+ with assertions enabled, C++17, Lean 4.37.1 and the pinned Mathlib tree. The public tag has the exact tree `e0d90ee8ecef022b3ab0b62217834245eb6d174a` of Astra Max snapshot `9973159dbddc01d0f09394cfd8b76c8b3705d686`. The bundle used Codex as author. The public commit records the combined additions under Ivaj on the unchanged v27 history. No bundle is required.

~~~sh
git clone --branch erdos-612-v29 --single-branch https://github.com/Ivaj1/erdos-612-even-case.git
cd erdos-612-even-case
test "$(git rev-parse HEAD^{tree})" = e0d90ee8ecef022b3ab0b62217834245eb6d174a
sha256sum --quiet -c SHA256SUMS-v27
# Only for full integration, omit for the isolated 333 cases
python3 fetch-v27.py --install
cd lean
lake exe cache get
~~~

The v27 manifest checks inherited files only. The [v29 SHA-256 list](SHA256SUMS-v29) in the documentation commit covers all 255 additions in the tag. Run it from the tagged root with `sha256sum -c /path/to/SHA256SUMS-v29`. Use a clean checkout after changing binary inputs because Lake can reuse stale elaboration results. The tagged README is the original v27 document. Follow these public checkout commands instead of the bundle instructions in the tag.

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
