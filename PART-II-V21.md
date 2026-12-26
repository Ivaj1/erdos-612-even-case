# Erdős 612(ii) · v21

This extends [v20](PART-II-V20.md) at `6687f5632fbdf49a8d69636d9888794518c2bcc4`. Part (i) is unchanged. This checkpoint has had no independent review.

**Lean proves 89 more positive cases.** A new uniform argument covers 75. Fourteen separate checks cover the others. The explicit rule has **484 positive cases still supported only by external integer checks**. The combined table has zero unknowns. A proof of the whole rule in Lean remains open.

## Statement and exact scope

For integers $r\ge 2$, $t\ge 1$, put $d=t(3r-1)$. The [original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks for a constant $C$ uniform over finite connected simple $K_{2r+1}$-free graphs of minimum degree **equal to** $d$ such that

$$
\operatorname{diam}(G) \le \frac{3r-1}{r}\frac{|V(G)|}{d}+C .
$$

[Claim](lean/Odd/States.lean) quantifies over all orders. [Eventual](lean/Odd/Eventual.lean) uses $|V(G)|\ge N$ and the coefficient $(3r-1)/(rd)$. The theorem `eventual_iff` absorbs smaller orders into the constant. Both constants may depend on the fixed parameters. Both versions use `G.minDegree = d`. The hypotheses $r\ge 2$, $d\ge 2$, $(3r-1)\mid d$ are equivalent to taking a positive integer multiplier in this domain.

The following explicit rule combines both levels of evidence. Its disjoint form is checked against `Progress.rule` in [OddAnchorTests](lean/OddAnchorTests.lean). All negative answers have unconditional proofs inherited via `Progress.necessary_rule`.

| Rank | Positive multipliers |
|---|---|
| 2 | all |
| 3 | $t\le21$ |
| 4 | $t\le16$ |
| 5, 6 | $t\le14$ |
| 7 | $t\le13$ |
| 8, 9, 12 | $t\le11$ |
| 10, 11, 13, 14, 15 | $t\le9$ or $t=11$ |
| $r\ge16$ | $t\le9$ |

The [entry point](lean/OddAnchor.lean) is the module **OddAnchor**. The following names are in the namespace `E612.Odd.Anchor`.

* `original` gives the displayed graph statement iff the explicit rule outside `remaining`. The theorem `asymptotic` gives the equivalent eventual version.
* `complete_initial` covers every multiplier for $2\le r\le37$. Theorems `complete_tail` and `tail_eventual` cover every multiplier for $r\ge475$. The theorem `other_columns` covers all ranks whenever $t\notin\{8,9\}$.
* **`E612.Odd.Anchor.finite_reduction`** is unconditional. It proves that the global explicit biconditional holds **iff** every graph statement in the two intervals $t=8,\ 42\le r\le88$ and $t=9,\ 38\le r\le474$ holds. The theorem `exact_remainder` gives a pointwise version. Theorems `conditional` and `conditional_eventual` require `Pending`, which is unproved.
* `admissible` gives an unconditional biconditional for all admissible $r,d$ using `evaluate`. It calls the exact decider on the two intervals. Theorem `finite_test` leaves the value of the finite Boolean test open.

The [query proof](lean/Odd/AnchorQuery.lean) counts the remainder and the 6,906,391 kernel positions in the v10 universe of 6,906,875 pairs.

| Remaining external evidence | Ranks | Count |
|---|---|---:|
| $t=8$, C11 | 42–88 | 47 |
| $t=9$, C11 | 38–192 | 155 |
| $t=9$, lattice | 193–474 | 282 |

The last of the 71 lattice blocks spans 471–476. Ranks 475 and 476 already have the new uniform proof. The [current intervals](out/odd-v21/intervals.csv) take precedence over the historical C11 and block metadata. The [offline page](out/odd-v21/consulta.html) and [query tool](lean/tools/odd/anchor/query.py) distinguish the evidence levels. Answers, known positions and index order agree byte for byte with v20.

## New uniform argument

For $t=9$ consider the end of a run of selected cuts in the five-width word. Write $g(r,x,p)=r-x/p$. For $p+q<100$, [AnchorPay](lean/Odd/AnchorPay.lean) retains the following lower bound on the boundary contribution.

$$
\frac{p}{2}g(r,x,p)^2+\frac{q}{2}g(r,y,q)^2+
\mathbf{1}_{3z\le r}\frac{r^2}{2}.
$$

In [AnchorBudget](lean/Odd/AnchorBudget.lean) the stopping conditions reduce the required payment to $r(r+1)/4$ times the maximum of $0$, $p-17$ and $(p+q-29)/2$. For the last term take tangents to both squares at $27r/199$. Use $x+y+z\le27r+q$ and distinguish the small-layer bonus from $3z>r$. For $p+q\ge100$ the coarser estimate suffices. The resulting price bound on $(x,z)$ is $r(r+1)/4$ times

$$
\max\left(0,\min\left(14r-26-x-z,\frac{d-2x-z-27}{2},\frac{d-x-2z-27}{2}\right)\right).
$$

[AnchorCycle](lean/Odd/AnchorCycle.lean) proves the transition and cyclic cancellation. [AnchorMove](lean/Odd/AnchorMove.lean) applies the moving cut with side loss $27/2$ instead of 17. This uses the same fixed word and the same absolute price bound at both ends.

The [integer surface](lean/tools/odd/anchor/ridge.json) has 5,788 vertices, 11,500 triangles in 16 groups and 1,774 exposed directed edges before the final joins. Its exact bounds are $U=13.95500186514$, $W=13.47142489549$. For $s=r-1/3$ the required inequalities are $(14-U)s\ge64/3$ and $(27/2-W)s\ge27/2$. They first hold simultaneously at 475. At 474 the first one fails for this surface. This only limits this certificate. The search used floating point proposals. [encode.py](lean/tools/odd/anchor/encode.py) reproduces the Lean data from the frozen integers. The kernel checks the faces, joins and boundary, including the final theorem `E612.Odd.Cross.Strip.Mesh.Beam.Anchor.high9` in [AnchorCertified](lean/Odd/AnchorCertified.lean).

The 14 individual proofs use the old C11 source with cropped caps 25 and 29. Eleven use `Table.Flex`. For $(r,t)=(41,8),(36,9),(37,9)$, [AnchorBox](lean/Odd/AnchorBox.lean) checks the actual radius $d+U\le1023$. For the next ranks at the same caps the radii are 1025 and 1046. The 11-bit coordinate representation used here needs room for twice the radius. A different encoding, a smaller proven cap or a new inequality is needed to continue this route.

## Block verification and the remaining work

The 83 symmetric tapes from v20 have 676,217,206 bytes in total. The 71 still relevant have 468,258,625 bytes and 362,274,657 fields. These are **external proposals**. Neither total is the size of the inputs to the Lean build. The [profile](out/odd-v21/profile.txt) regenerates one block at a time and matches its v20 tape digest. Horizontal run coding still needs 1,394,028 runs for 1,779,197 fields in the first block and 8,398,349 runs for 10,724,959 fields in the last.

[AnchorScan](lean/Odd/AnchorScan.lean) instead works along diagonals. It reads two 12-bit biased differences per 24-bit lane. Multiplication by a repunit gives all prefix sums modulo the full width. For at most 512 lanes each prefix is bounded by $512\cdot8190=4193280$. Removing the high half difference gives the other parity without borrowing. The comparison puts the extra unit on the right so equality is accepted. A test on the first block caught an overly strict early implementation. `Scan.sound` and `Scan.paid` prove the decoded inequality. `Scan.claim` states the remaining obligations for the graph. [AnchorDemo](lean/Odd/AnchorDemo.lean) checks a 793-position segment padded by one duplicate and a 1,024-position segment.

The external scan of 71 blocks made 52,154,582 batches covering 5,050,611,988 comparisons with 34,963,800 duplicate padding positions. It took 221.215 seconds with a largest child RSS of 168,100 KiB. It uses a rational slope bound for skipping tests, which can retain extra strips compared with the earlier rounded integer shortcut. The original, unreflected checks made 10,050,935,171 comparisons. At present Lean does not prove that the generated batches cover all required transitions, that shared prices agree between batches, or that all the price and slope bounds hold on the decoded grids. The two examples do not close a block. The C11 remainder has 31,506,211,808 original recorded checks and 43,926,625,437 payload bytes across 202 certificates.

A [separate kernel measurement](out/odd-v21/benchmark.txt) used deterministic samples of 4,096 batches at each end of the range. Lean checked all 8,192 batches, covering 787,562 entries plus 5,566 padding positions, in 36.946 seconds including imports. An import-only control took 6.005 seconds. The 5,234,689-byte temporary source is regenerated by [benchmark.py](lean/tools/odd/anchor/benchmark.py). This measures arithmetic on independent streams. A promising next step is a proof of the affine endpoint guards of `Grid.generate` together with a single indexed diagonal representation shared across overlapping strips. Expanding every overlapping strip as a new literal would repeat much of the same data.

## Reproduce from a clean checkout

Check out the v21 source commit or unpack its source archive. Use the repository root as the starting directory. The tested cloud configuration was Linux x86-64, Lean 4.37.1, the committed Mathlib lockfile, Python 3.12.14 and g++ 14.2.0 with C++17. Use elan or the pinned toolchain. The build preparation uses the Python standard library. The optional XZ reconstruction used XZ Utils 5.8.1. The optional HTML test used Node 24.22.3.

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v21.sh --prepare
bash tools/odd/build-v21.sh
bash tools/odd/audit-v21.sh
bash tools/odd/replay-v21.sh
~~~

**Default `lake build` omits this theorem.** After preparation, the named command is `LEAN_NUM_THREADS=1 lake build OddAnchor Odd.AnchorDemo`. The first target includes the theorem. The second builds the independent scan regressions used by the audit. The build wrapper runs preparation and checksums before invoking Lake. The audit runs `lake env lean OddAnchorTests.lean` and checks all axiom reports, the evidence table, the integer mesh and the input inventory. The replay wrapper runs `lake env leanchecker --verbose` for the 43 new modules in groups. It accepts `credit`, `data`, `bridge` and `scan` to replay individual groups. All relative binary paths in Lean resolve from `lean/`.

**Cache invalidation matters.** Lake does not track the files opened by the two binary readers. If any binary or manifest has changed, or a cache has unknown provenance, first restore the matching source and binary versions. Move stale generated directories `lean/.lake/{weave,atlas,beam,anchor}` aside before regenerating. The scripts reject unexpected checksums. Then from `lean/` run

~~~sh
bash tools/odd/build-v21.sh --fresh
bash tools/odd/audit-v21.sh
bash tools/odd/replay-v21.sh
~~~

After preparation and checksum verification, `--fresh` uses `lake clean erdos612full` to invalidate the project's own compiled outputs, including every reader and dependent module. This retains the dependency cache. A deliberately updated dataset requires an independently reviewed new manifest and a fresh build. Never use `--record` to bypass a checksum error. For a first checkout the regular build suffices.

### Inputs and extraction

The [file manifest](lean/tools/odd/anchor/binary-inputs.csv) lists every path relative to the repository root, exact byte count, SHA-256, consuming module or generator, group and storage class. [inputs.py](lean/tools/odd/anchor/inputs.py) traverses the project's imports from OddAnchor and checks the 58 literal input paths used by `Odd.CreditLoad` and `Odd.WeaveLoad`, plus the two upstream XZ files. The [archive manifest](lean/tools/odd/anchor/extraction.json) gives exact names, hashes, sizes and extraction rules for each optional ZIP.

| Group | Root-relative path pattern | Files | Bytes | Source in a complete checkout |
|---|---|---:|---:|---|
| credit | `lean/tools/odd/credit/*.c11` | 12 | 84,281,624 | Tracked, reproducible by `anchor/tracked.py` |
| weave | `lean/.lake/weave/*.raw` | 4 | 533,839,914 | Generated by `weave/prepare.py` |
| atlas | `lean/.lake/atlas/*.c11` | 10 | 64,757,660 | Generated by `atlas/credit.py` |
| beam | `lean/.lake/beam/*.c11` | 18 | 170,738,946 | Generated by `beam/compact.py` |
| anchor | `lean/.lake/anchor/*.c11` | 14 | 207,123,233 | Generated by `anchor/prepare.py` |
| reserve | `out/odd-v13/reserve*.r12.xz` | 2 | 19,474,408 | Upstream tracked inputs, reproducible by `anchor/tracked.py` |

**Direct inputs total 1,060,741,377 bytes.** Of these, 976,459,753 bytes are generated under `lean/.lake`. Including the two upstream files gives 1,080,215,785 bytes. All 60 were reproduced byte for byte from tracked text and code in this environment. No nonregenerable proof inputs need separate distribution. The six optional ZIPs total 155,252,193 bytes. The largest is 84,422,110 bytes, below 2 GiB. All ordinary files in this Git tree are smaller than 100 MiB. No build products belong in the archives.

For a separate check of the binary sources, run these commands from `lean/`. The first reconstructs the tracked 12 C11 files and both XZ containers in temporary storage. Add `--restore-missing` only if a tracked file is missing. This never replaces existing files. The exact compressed output can depend on the XZ version. Use the tracked containers if the local encoder differs. The second command reconstructs the four generated groups and checks the uncompressed R12 data and C11 samples. The third reproduces the six ZIPs one by one and tests extraction against the manifest. The archived bytes used zlib 1.3.2.

~~~sh
python3 tools/odd/anchor/tracked.py
bash tools/odd/regenerate-v21.sh
python3 tools/odd/anchor/repack.py
~~~

To use the optional caches, place just the six named ZIPs in a directory and set `CACHE_DIR` to its absolute path. Start at the repository root. The verification reads all members, checks the exact member lists and compares every SHA-256. Extraction preserves any existing files.

~~~sh
(cd lean && python3 tools/odd/anchor/archives.py "$CACHE_DIR")
for g in credit reserve weave atlas beam anchor
do
    unzip -n "$CACHE_DIR/erdos-612-ii-v21-$g.zip"
done
(cd lean && bash tools/odd/build-v21.sh --prepare)
~~~

To regenerate the ZIPs after preparation, run `python3 tools/odd/anchor/archives.py NEW_DIRECTORY --create` from `lean/` with a new empty directory. To reproduce the auxiliary checks separately, use

~~~sh
python3 tools/odd/anchor/query.py --check
python3 tools/odd/anchor/query.py 41 --d 976
python3 tools/odd/anchor/query.py 42 8
python3 tools/odd/anchor/query.py 474 9
python3 tools/odd/anchor/query.py 475 --d 12816
node tools/odd/anchor/check_ui.mjs
python3 tools/odd/anchor/profile.py --all
python3 tools/odd/anchor/benchmark.py
~~~

The historical C11 integer checks can also be regenerated using `python3 tools/odd/weave/reproduce.py --block 8 42 88` and `python3 tools/odd/weave/reproduce.py --block 9 38 192`. These expensive external checks were inherited from earlier checkpoints. No new proof relies on trusting their output.

### Recorded costs and checks

The [incremental build stages](out/odd-v21/build.txt) culminated in a successful named build of 21,690 jobs including cached dependencies. The four main stages for the 14 new C11 inputs and the uniform proof took 150.206, 811.876, 462.323 and 336.552 seconds respectively. The final warm build took 35.623 seconds. The largest child RSS recorded across successful build stages was 6,959,976 KiB. The [audit](out/odd-v21/audit.txt) took 32.262 seconds and checked 75 transitive axiom reports and 39 examples. The only allowed dependencies were `propext`, `Classical.choice` and `Quot.sound`. The [new module replays](out/odd-v21/replay.txt) used 18 calls totaling 2,345.009 seconds, largest child RSS 5,828,208 KiB. Several stages ran concurrently. These sums are not wall time for a cold build.

The cloud had a four-core quota, a 16 GiB memory limit and a 32 GiB filesystem shared with previous work. The new 43 compiled module files alone occupied 1,185,439,080 bytes, including 1,119,285,184 for the 14 C11 modules. RSS figures are per process. They exclude simultaneously running processes. Serialize large jobs on small machines. The [input checks](out/odd-v21/regenerate.txt) include an independent byte-level reconstruction, verification of all ZIPs, and an extraction test. The complete historical build and replay were not rerun from an empty cache. The test scripts use the existing dependency cache and stepwise regeneration. No blanket cold-build time or disk requirement is inferred.

Related work includes [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for $r=2$, [Chen–Chen](https://arxiv.org/abs/2609.03346) for sufficiently large degrees and [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite searches. No priority claim is made for those results.
