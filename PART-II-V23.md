# Erdős 612(ii) · v23

Based on [v22](PART-II-V22.md), commit `18760075f1fa25d821f835e9f9c11274911b6cd0`. Part (i) is unchanged. There has been no independent review of v23.

**Five more affirmative graph statements have Lean proofs.** These are $t=9$ at $r=41,196,197,198$ and $t=8$ at $r=45$. The explicit answer table is complete using two levels of evidence. An unconditional proof of the formula in Lean is still missing for **448 pairs**.

## Graph statement

For integers $r\ge2$ and $t\ge1$ put $d=t(3r-1)$. The [original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks whether all finite simple connected $K_{2r+1}$-free graphs $G$ of minimum degree **equal to** $d$ satisfy

$$
\operatorname{diam}(G) \le \frac{3r-1}{r} \frac{|V(G)|}{d} + C .
$$

The constant may depend on the fixed parameters. [Claim](lean/Odd/States.lean) quantifies over all graph orders. [Eventual](lean/Odd/Eventual.lean) allows a further cutoff $N$ and writes the coefficient as $(3r-1)/(rd)$. The proof `eventual_iff` absorbs smaller orders into the additive constant. Both versions require `G.minDegree = d`. The positive multiplier domain is equivalent to $2\le r$, $2\le d$, $(3r-1)\mid d$.

The following is the combined rule. The [tests](lean/OddGullyTests.lean) prove that this disjoint form agrees with `Progress.rule`. All negative answers are covered by `Progress.necessary_rule`.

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

## Exact status in Lean

The [main module](lean/OddGully.lean) uses namespace `E612.Odd.Gully`. The following is the entire set `remaining` defined in [GullyQuery](lean/Odd/GullyQuery.lean). These are affirmative cases supported by the earlier external integer checks.

| $t$ | $r$ inclusive | Count | Missing kernel evidence |
|---:|---|---:|---|
| 8 | 46–85 | 40 | individual C11 |
| 9 | 42–192 | 151 | individual C11 |
| 9 | 199–455 | 257 | 66 price blocks |
| | **Total** | **448** | |

* `original` states the graph biconditional outside this set, with the formula expanded. `asymptotic` gives the version with an order cutoff. Among the consequences for all positive $t$ are `complete_initial` for $2\le r\le41$, `complete_middle` for $193\le r\le198$ and `tail_eventual` for $r\ge456$.
* `finite_reduction` is an unconditional equivalence between the entire proposed classification and the conjunction of the 448 **graph statements** above. Either a direct proof or a certificate can establish them. `conditional_eventual` gives the classification under the sufficient witness hypothesis `Pending`. The proof `block_inventory` counts exactly 66 proposed blocks and identifies the last as 453–458. The overlap with the already proved tail at 456–458 is counted only once.
* `admissible` gives an unconditional algorithmic biconditional for every admissible $r,d$. Its `evaluate` calls `Scalar.solve` on the remaining set. `finite_test` expresses the full formula as one finite calculation. This calculation has not been evaluated by the kernel.
* All 6,906,875 positions of the historical v10 table are affirmative. There are **6,906,427 kernel positions**, **448 external** and **zero unknown**. The [current intervals](out/odd-v23/intervals.csv) determine evidence. The earlier certificate and block lists deliberately include old proposals superseded by proofs. The tests include the nonmonotone exceptions.

## Proof of the 196–198 block

[SlabLeaders](lean/Odd/SlabLeaders.lean) selects the last maximizer over the legal slots for a scheduled triple $(p,q,w)$. A maximizer outside the tight region is paid by induction on $p+w$ and the smoothness inequalities. [GullySound](lean/Odd/GullySound.lean) invokes `leaders_iff`. The concrete proof covers all tight candidates in the retained stripes, including some that cannot be leaders. It does not assume correctness of v22's experimental ray tests. In particular v22's count 110,941 belongs to 193–195. The analogous count 127,733 for 196–198 is also a diagnostic.

Write $K=(2q-27)k+9-q$ where $k=a$ for $q\le13$ and $k=b$ otherwise. On a legal slot the denominator is $D=x+z+K>0$. [GullyProjection](lean/Odd/GullyProjection.lean) separates the single possible equality row $z+p=q+1$ when $q\ge14$ and $p>1$. On the side $z+p\ge q+2$, the inequality $K>(q-1)q$ forces $x>q$ by the first lower guard. The other lower guard then also applies. Adding the bounds $(p-1)D\le qx$ and $(w-1)D\le qz$ gives

$$
(q+2-p-w)D\ge qK,\qquad p+w<q+2,\qquad
z\ge\left\lfloor\frac{(w-1)K}{q+2-p-w}\right\rfloor.
$$

The conservative floor is sufficient for exclusion. The lemmas `shallow_start` and `shallow_stop` treat the small-$q$ side. `projected` proves that every required point is either on the exceptional row or in the retained range. The scheduler counts 615,645 retained row occurrences and 5,222 stripe checks in 268 proof chunks. The 30 modules for $7\le q\le36$ cover all $109^2$ candidate pairs per $q$. Lean proves coverage by joining adjacent half-open ranges, independently of the scheduler's size estimates.

The [input](lean/tools/odd/gully/emit.cpp) stores each row length in two bytes and the reverse price differences for only its supported columns. At 196–198 this takes 3,795,269 bytes for the differences plus 5,542 for lengths. Coordinates and inactive suffixes are implicit. [GullyLoad](lean/Odd/GullyLoad.lean) constructs terms from these numbers. Their interpretation as a candidate price function is checked by the kernel. A page holds 256 rows of 24-bit lanes during evaluation. A translated window touches at most two pages, with up to 240 rows per stripe. [GullyTile](lean/Odd/GullyTile.lean), [GullyGeometry](lean/Odd/GullyGeometry.lean), [GullyMove](lean/Odd/GullyMove.lean) and [GullySlope](lean/Odd/GullySlope.lean) prove indexing, the masks, comparisons, common price offset, size and gradient conditions, including crossings. The proof needs no dense square input file and uses temporary packed windows during checking.

The completed theorem is `E612.Odd.Cross.Strip.Slab.Gully.solved` in [GullyCertified](lean/Odd/GullyCertified.lean). It gives `Claim r d` for every $196\le r\le198$ and $d=9(3r-1)$. The pilot and remaining stripe builds took 51.471 and 546.549 seconds with a peak child RSS of 7,668,376 KiB. The cost of the supporting lemmas and replays is recorded separately. The data module occupies 11,829,328 bytes of `.olean`, compared with 67,080,472 bytes for the preceding 193–195 board.

## Covering an interval with price inequalities

The following theorems apply to **all** intervals $193\le a\le b$. Only the preceding packed implementation has the current limit $b\le205$.

1. Fix $p,q,w,z$. In [GullyHull](lean/Odd/GullyHull.lean) `Active` means `Slot` and `Tight`. The lemma `between` proves that the active columns have no holes, including the exception $x+w=q+1$. `Edges.mem` turns endpoint membership and failure at the two outside neighbours into an exact characterization of this interval. Every active point has such endpoints.
2. Write $D_i=G(i+w-q,z)$ and $S_i=G(i,z+p-q)$. [GullySegments](lean/Odd/GullySegments.lean) bounds the change at every $l\le i\le h$. The two corner bounds are $D_l-S_h+0.85(h-l)$ and $D_h-S_l+0.43(h-l)$. Alternatively subtract the same linear function from both rows and use
$$
 D_i-S_i\le\max_{l\le j\le h}(D_j-cj)-\min_{l\le j\le h}(S_j-cj).
$$
`Covers.bound` proves the result by induction on a list of inclusive right endpoints, with no missing column, overrun or empty step. In `segmented_iff` a single paid legal slot per nonempty scheduled triple can dominate every segment. This anchor may lie outside the tight part.
3. [GullyWords](lean/Odd/GullyWords.lean) instead compares with the allowed budget $p+q+w-27-\max(0,q-9)/a$. Each natural word $16(n-1)+j$ encodes a positive length $n$ and one of 16 slopes. `coded_iff` proves equivalence with `Block`. A proof can always use unit intervals. [GullyFinish](lean/Odd/GullyFinish.lean) proves `E612.Odd.Gully.coded_pending` and `formula_of_words` for the 66 proposed blocks and 191 C11 witnesses. Their existence remains an obligation.
4. [GullyTrace](lean/Odd/GullyTrace.lean) records the terminal displacement $\delta$ and minimum and maximum $L,H$ of a row relative to its first value after the slope adjustment. Adjacent intervals share one endpoint. Their combined record is
$$
(\delta_1+\delta_2,\ \min(L_1,\delta_1+L_2),\ \max(H_1,\delta_1+H_2)).
$$
`Trace.Valid.join` checks the bounds and attainment. `Trace.Valid.reuse` allows a different origin when all adjusted first differences agree. `Trace.tilt_iff` proves the exact comparison $D_l-S_l+H_D-L_S\le m$ with both starting prices restored. A dictionary of records still needs proof of these difference equalities for every use.
5. [GullyExample](lean/Odd/GullyExample.lean) checks a complete nonconstant row of the actual data with $(p,q,w,z)=(24,10,2,182)$ and $2101\le x\le2107$. Word 107 selects length 7 and slope $12/196$. Without adjustment the range bound is $1790/196$, larger than the budget $1763/196$. The adjusted bound is $1742/196$. [GullyRepeat](lean/Odd/GullyRepeat.lean) proves the adjusted comparison again by reusing two consecutive increments between the two rows. It checks equality of the increments directly from the actual prices. Both sample proofs are independent of the completed block theorem.

### External measurements and remaining obstacle

The [profile](out/odd-v23/profile.txt) separates the producer, the ordinary integer checker and the two cache counts. It is possible to construct plans without first locating the maximizing slot. The ordinary reader clips the rows, verifies the full interval and recomputes both extrema for each segment. The stream uses unsigned LEB128 in the row order of [words.cpp](lean/tools/odd/gully/words.cpp). The diagnostic on 196–198 also checks rejection of truncation, trailing data and an overlong segment.

| Block | Active columns across rows | Nonempty rows | Tilted segments to budget | Encoded bytes |
|---|---:|---:|---:|---:|
| 196–198 | 51,512,237 | 575,521 | 4,783,980 | 5,561,971 |
| 199–201 | 53,100,083 | 584,420 | 4,982,565 | 5,790,171 |
| 295–298 | 117,079,419 | 868,018 | 10,530,693 | 12,115,893 |
| 453–458 | 277,028,892 | 1,335,206 | 24,134,639 | 27,545,253 |

For 196–198, a full scan found 1,829 **tight** leaders among 3,066 triples with slots. Proving dominance of the other points is the expensive part. The greedy corner comparison used 14,321,569 segments. Tilting against a single anchor used 5,186,926. The smaller number above uses the budget directly. These are measured feasible plans. No claim of optimality is made.

[reuse.py](lean/tools/odd/gully/reuse.py) measures two representations on identical words. The first counts the nodes needed for two overlapping power-of-two intervals per query with recursive halving. The second uses [trace.cpp](lean/tools/odd/gully/trace.cpp) to split the increments at the midpoint and identify equal adjusted sequences by exact ordered child IDs. It cross-checks the lower and upper values needed in the inequality against the direct reader.

| Block | Nodes by position | Nodes by adjusted increments | Distinct requested records in the second method |
|---|---:|---:|---:|
| 196–198 | 54,638,743 | 10,559,967 | 1,406,719 |
| 199–201 | 56,483,949 | 10,652,899 | 1,428,803 |

The second representation includes one empty record. A prototype kept one copy of an increment per slope. The final one shares equal adjusted increments across selectors. This explains the slightly lower final count. The two-block diagnostic took 167.257 s with 747,024 KiB peak child RSS. Counts refer to logical records, not sizes of Lean proof terms. In 196–198, monotonicity of both adjusted rows on each chosen segment accounts for just 11,137,803 of 51,512,237 columns. An endpoint-only check using that extra hypothesis would miss most of the work.

The [interval census](out/odd-v23/widths.csv) takes 5.741 s by counting intervals without visiting individual columns. Across the full 66 external blocks it reports 61,825,157,326 legal slots, 60,485,824 nonempty active rows and 9,122,512,652 active columns. The counts include the last block's overlap at 456–458. The historical v18 comparison count uses different tests. The v20 tapes of these blocks occupy 421,071,405 bytes of the original 676,217,206 bytes for 83 blocks.

**What remains to implement.** The cache search and the uncompressed integer checker still read every active column. Only the sample uses the word and trace checks on actual prices inside Lean. The separate full proof for 196–198 uses packed stripes. For 199–201, a practical next test is to emit balanced interval proofs of the first differences in large packed groups, justify every dictionary reference to those prices, and link every nonempty row to a complete word list. Missing rows must be proved empty. The unbounded equivalences and dictionary lemmas alone do not establish these concrete obligations. A table of ten million proof objects with one separate elaboration per node would defeat the purpose of grouping.

## Small witnesses

[GullyCredit](lean/Odd/GullyCredit.lean) constructs the coordinate terms algebraically. For each rotated triangular row it omits leading and trailing zero bits and pastes the remaining terms with their offsets. `gather` checks up to four consecutive widths in one kernel calculation. `joinRows` proves there is no gap. The inherited 12-bit verifier checks the walls and the retained entries and handles the tail. This implementation still requires separate witnesses at each rank.

| $r,t$ | Exact degree | Width cutoff | Input bytes | Compiled module bytes | Lake module time |
|---|---:|---:|---:|---:|---:|
| 45, 8 | 1,072 | 25 | 19,749,391 | 41,984,800 | 300 s |
| 41, 9 | 1,098 | 29 | 23,367,736 | 51,002,936 | 414 s |

The 191 remaining historical proposals have 43,391,016,399 bytes of original payload and 31,122,229,434 external checks. The condition $d+U\le2047$ alone permits $r\le84$ for $t=8$ and $r\le75$ for $t=9$ at the recorded cutoffs. There are 73 outstanding pairs within this limit and 118 beyond it. The limit gives no certificate by itself. More compression of the rotated costs or a uniform argument is needed.

## Reproduction

Use a clean source checkout or the complete v23 source ZIP. Start at the repository root with the pinned toolchain (Lean 4.37.1 and locked Mathlib), Python 3.10+ with assertions enabled, Bash and a C++17 compiler. The cloud used Linux x86-64 and g++ 14.2. Node 18+ enables the optional offline JavaScript regression. The checks need no numerical optimizer.

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v23.sh --prepare
bash tools/odd/build-v23.sh
bash tools/odd/audit-v23.sh
bash tools/odd/replay-v23.sh
~~~

Plain `lake build` omits the new targets. The named step runs `LEAN_NUM_THREADS=1 lake build OddGully Odd.GullyFinish Odd.GullyExample Odd.GullyRepeat`. On memory-constrained systems, first build `Odd.GullyC41T9` and `Odd.GullyC45T8` one at a time after preparation, with `LEAN_NUM_THREADS=1`. Avoid concurrent heavy replays during these stages. The replay script targets v23 only. Its stages `stripes`, `small`, `proof` and `result` may also be run separately. The [tests](lean/OddGullyTests.lean) print the transitive axioms and check the graph parameters and interval boundaries.

**If witness data have changed or the build cache is uncertain**, restore the correct tracked inputs and move any stale generated groups under `lean/.lake/{weave,atlas,beam,anchor,slab,gully}` aside. Run `bash tools/odd/build-v23.sh --fresh` in `lean/` instead of the normal build, followed by the audit and replays. Lake does not track the external files consumed by the elaborators. The script reconstructs missing inputs, refuses mismatched checksums and uses `lake clean erdos612full` to invalidate the project build while retaining dependencies. The optional `bash tools/odd/regenerate-v23.sh` rechecks the new input generation against existing bytes. Its `--all` option also repeats the historical recomputation.

### Binary inputs

The [manifest](lean/tools/odd/gully/binary-inputs.csv) lists every root-relative path, size, SHA-256, consumer and origin. A complete checkout suffices. All archives are optional. The [extraction manifest](lean/tools/odd/gully/extraction.json) records archive names and digests. The three new files add 46,917,938 expanded bytes and 4,660,397 compressed bytes in the `gully` ZIP.

| Group | Files | Expanded bytes | Origin under `lean/tools/odd/` |
|---|---:|---:|---|
| credit | 12 | 84,281,624 | tracked |
| weave | 4 | 533,839,914 | `weave/prepare.py` |
| atlas | 10 | 64,757,660 | `atlas/credit.py` |
| beam | 18 | 170,738,946 | `beam/compact.py` |
| anchor | 14 | 207,123,233 | `anchor/prepare.py` |
| slab | 7 | 140,096,823 | `slab/prepare.py` and `slab/small.py` |
| gully | 3 | 46,917,938 | `gully/prepare.py` and `gully/small.py` |
| **Direct inputs** | **68** | **1,247,756,138** | **1,163,474,514 generated bytes** |
| reserve | 2 | 19,474,408 | tracked upstream inputs |
| **Full inventory** | **70** | **1,267,230,546** | |

To use only the new archive, extract it at the repository root with `unzip -n` before preparation. For a full set, run `python3 tools/odd/gully/archives.py DIR` in `lean/` to check all eight ZIPs. Extract at the root as directed in the JSON. The six v21 groups, the v22 slab group and the new gully group total 176,060,061 compressed bytes. After preparation, `python3 tools/odd/gully/archives.py DIR --create` can reconstruct them. Byte-identical ZIPs use the recorded compression library version. No ordinary Git blob over 100 MiB is needed.

### Queries and optional diagnostics

~~~sh
python3 tools/odd/gully/query.py --check
python3 tools/odd/gully/query.py 45 --d 1072
python3 tools/odd/gully/query.py 198 9
python3 tools/odd/gully/query.py 199 9
python3 tools/odd/gully/compare.py
python3 tools/odd/gully/inventory.py
python3 tools/odd/gully/profile.py --extra
python3 tools/odd/gully/words.py 196 199 295 453
python3 tools/odd/gully/reuse.py
~~~

The offline [HTML](out/odd-v23/consulta.html) accepts either $t$ or $d$. The three bitplanes each have 863,360 bytes. Bit $i$ is bit $i\bmod8$ of byte $\lfloor i/8\rfloor$ from the least significant end. Read `known.bits` before `positive.bits`, and `kernel.bits` for the evidence level. [catalog.json](out/odd-v23/catalog.json) supplies the offsets. The comparison checks that the earlier answers and known bits are byte-identical and exactly five kernel bits changed. The optional argument `--save DIR` to `words.py` writes new cut streams into an existing directory. These streams are outside the Lean input manifest.

To reproduce historical external checks use `python3 tools/odd/weave/reproduce.py --block 8 46 85`, `python3 tools/odd/weave/reproduce.py --block 9 42 192` and `python3 tools/odd/strip/blocks.py --rank 199` or its `--all` option. Historical exhaustive runs were retained.

## Verification and resources

The machine had a four-core quota, a 16 GiB memory limit and 492,793,856 free bytes at the start. [Storage log](out/odd-v23/space.txt) records the lossless compression of transient setup arguments and diagnostic logs after comparison. Checkpoints, binary inputs and Lean caches were preserved.

* The [staged builds](out/odd-v23/build.txt) include a corrected tactic and a failed concurrent C11 job with exit 137 under memory pressure. The isolated retry took 376.206 s and peaked at 9,088,484 KiB. The final named command passed with 21,990 jobs including the cached dependencies. The 55 new modules occupy 116,234,464 bytes of `.olean` files.
* The [axiom audit](out/odd-v23/audit.txt) checked 106 transitive reports and 46 kernel examples in 61.384 s. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. The [leanchecker log](out/odd-v23/replay.txt) covers every new compiled module. Ten successful replay invocations took 2,831.702 s summed across commands, with peak child RSS 9,613,124 KiB. Some jobs overlapped. These timings are incremental measurements.
* The [reconstruction log](out/odd-v23/regenerate.txt) records byte-for-byte regeneration of the three new inputs, validation of the four import closures, all archive digests and members, and identical reconstruction and test extraction of the new ZIP. A fresh historical build and full historical replays were not repeated.

Related work includes [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for $r=2$, [Chen–Chen](https://arxiv.org/abs/2609.03346) for sufficiently large degrees and [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite searches. See [v21](PART-II-V21.md) and its antecedents for the inherited reductions. No priority claim is made for earlier results.
