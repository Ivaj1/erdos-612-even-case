# Erdős 612(ii) · v22

Based on [v21](PART-II-V21.md), commit `def16e70e795e93124d935e432467f9fc50d2249`. Part (i) is unchanged. This checkpoint has had no independent review.

**31 more affirmative answers are proved in Lean.** The combined answer table is complete. The explicit formula still needs kernel proofs of **453 positive graph statements**. The formula, the external certificates and the kernel proofs have distinct roles below.

## Graph statement

For integers $r\ge2$ and $t\ge1$ put $d=t(3r-1)$. The [original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks whether all finite simple connected $K_{2r+1}$-free graphs $G$ of minimum degree **equal to** $d$ satisfy

$$
\operatorname{diam}(G) \le \frac{3r-1}{r} \frac{|V(G)|}{d} + C .
$$

The constant may depend on the fixed parameters. [Claim](lean/Odd/States.lean) quantifies over all graph orders. [Eventual](lean/Odd/Eventual.lean) allows a further cutoff $N$ and writes the coefficient as $(3r-1)/(rd)$. The proof `eventual_iff` absorbs smaller orders into the additive constant. Both versions require `G.minDegree = d`. The positive multiplier domain is equivalent to $2\le r$, $2\le d$, $(3r-1)\mid d$.

The following is the combined rule. The [tests](lean/OddSlabTests.lean) prove that this disjoint form agrees with `Progress.rule`. All negative answers are covered by `Progress.necessary_rule`.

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

The [main module](lean/OddSlab.lean) is **OddSlab**. The following theorem names belong to `E612.Odd.Slab`.

* `original` proves the displayed statement iff the formula outside `remaining`. The theorem `asymptotic` gives the equivalent statement for sufficiently large orders. The theorems `complete_initial`, `complete_middle` and `tail_eventual` cover all multipliers for $2\le r\le40$, $193\le r\le195$ and $r\ge456$ respectively. Theorem `other_columns` covers every rank for $t\notin\{8,9\}$.
* **`E612.Odd.Slab.finite_reduction`** proves unconditionally that the global asymptotic formula is equivalent to the conjunction of the graph statements in the three intervals below. The right side requires no particular certificate format. Theorems `conditional` and `conditional_eventual` use the stronger, still unproved premise `Pending`.
* `admissible` is an unconditional equivalence on the original divisible degree domain using the exact algorithm `evaluate`. It calls `Scalar.solve` inside the three intervals. Theorem `finite_test` isolates an unevaluated Boolean test. Neither result proves its 453 expected answers.

| External integer certificates still needed in Lean | Ranks | Positive pairs |
|---|---|---:|
| C11 at $t=8$ | 45–85 | 41 |
| C11 at $t=9$ | 41–192 | 152 |
| 67 price blocks at $t=9$ | 196–455 | 260 |

[SlabQuery](lean/Odd/SlabQuery.lean) proves `total_count` and `kernel_count`. Of the 6,906,875 historical v10 positions, 6,906,422 now have kernel proofs and 453 have exact external evidence. Zero are unknown. The historical manifest retains overlaps. For example the last relevant block spans 453–458, and the uniform proof starts at 456. Use [intervals.csv](out/odd-v22/intervals.csv) for the current evidence. The [offline page](out/odd-v22/consulta.html) and [command-line query](lean/tools/odd/slab/query.py) also implement the formula outside the historical table. Each of the three planes has 863,360 bytes. Known and positive bits are byte-identical to v21, and exactly 31 kernel bits changed from zero to one.

## A complete board in the kernel

[SlabCertified](lean/Odd/SlabCertified.lean) proves `E612.Odd.Cross.Strip.Slab.solved` for $t=9$, $193\le r\le195$. One price function covers all three ranks. Its source is the integer search in [grid.cpp](lean/tools/odd/strip/grid.cpp) and [emit.cpp](lean/tools/odd/slab/emit.cpp). The [loader](lean/Odd/SlabLoad.lean) supplies natural number literals, never a truth value. The prover checks all the obligations.

* The shared index is $x+14bz$ at upper rank $b$. The coordinates, activity mask, three price bounds and five slope bounds are checked on the same array. The 24-bit lanes contain signed prices offset by 131072 and an activity bit. The two shifted reads refer to the same board. This resolves cross-batch price coherence.
* For fixed excesses $(p,q,w)$ let $D=x+z+(2q-27)k+9-q$ where $k=a$ for $q\le13$ and $k=b$ otherwise. On the frontier $D>0$. The [projection](lean/Odd/SlabRange.lean) bounds $D$ and the row $z$. The [transfer](lean/Odd/SlabMove.lean) checks both non-strict guards $qx\le Dp$, $qz\le Dw$ and the price inequality for the two active endpoints $(x,z+p-q)$ and $(x+w-q,z)$. The kernel proves the shift identities and the bounds that exclude carries. The automatic slope payment and the narrow range lemma handle skipped triples.
* [SlabChunk](lean/Odd/SlabChunk.lean) concatenates half-open ranges. [SlabSound](lean/Odd/SlabSound.lean) covers every $7\le q\le36$ and each of the $109^2$ possible $(p,w)$ at that $q$. The generated proof has 348 chunks across 30 modules. The scheduler reports 3,076 bands and 1,030,617 rows, or 2,813,584,410 padded lanes. These include unused positions. The previous diagonal representation had 449,230 batches and 24,981,998 entries for this block. They measure different operations. `block193.claim` supplies the bridge to graphs.

The four successful incremental stages of this block took 49.595, 75.870, 377.432 and 72.213 seconds. A previous 103.004-second attempt built two dependencies and was interrupted during data loading. The [build record](out/odd-v22/build.txt) retains that attempt. The successful stages took 575.110 seconds in total, excluding the earlier attempt, development trials and replay. The largest child RSS was 8,489,180 KiB.

## Two reductions independent of lane size

[SlabPeaks](lean/Odd/SlabPeaks.lean) and [SlabLeaders](lean/Odd/SlabLeaders.lean) prove equivalent criteria for **every** $193\le a\le b$, with rational prices and no word-size restriction. They can be used on all 67 remaining blocks. They preserve the full slope and size conditions of `Block`.

For each triple the closed guards, strict activity tests and bounds on both axes define a larger set `Slot` containing the original frontier. On it maximize the destination price minus the source price. Among ties choose the greatest $x$, then the greatest $z$. Such a maximum exists on every nonempty strip because the projected set is finite. At the selected point the difference strictly exceeds the mean of its values at any opposite pair of legal lattice points. Thus one can discard interiors with affine differences. The theorem `peaks_iff` justifies this even on the enlarged domain. Necessity follows by lowering the outer excesses to a frontier pair and using `Smooth.lift`.

A stronger reduction keeps **only frontier points**, while allowing comparisons with neighbours **off** the frontier. `tight_iff` recovers the exact frontier using strict inequalities for the previous integer when $p+w$ exceeds the required floor. A bound that is tight solely because of the endpoint positivity constraint must also be retained. The equalities $z+p=q+1$ and $x+w=q+1$ handle precisely this case.

To see why the larger comparison set works, fix $q$ and induct on $p+w$. If the selected maximum is on the frontier, pay it directly. Otherwise `nonfront` lowers $p+w$ strictly, obtains the payment from the induction hypothesis on the smaller frontier and uses smoothness to lift it back. Every other point of the same strip has a smaller or equal price difference. The argument never assumes that a chain of arbitrary proposed deletions terminates.

* `E612.Odd.Cross.Strip.Slab.leaders_iff` permits a single maximizing location per triple if its maximality and tie rule are established. `Leader.unique` proves uniqueness.
* `E612.Odd.Cross.Strip.Slab.cover_iff` gives a local alternative. At each tight candidate either verify the payment or supply a legal point on the same strip with larger difference, or equal difference and larger lexicographic coordinates. A deletion witness need not itself be tight.
* `E612.Odd.Slab.leader_reduction` is equivalent to the outstanding certificate premise, and `covered_formula` connects the local alternative and the outstanding C11 evidence to the original asymptotic graph statement.

The [external experiment](lean/tools/odd/slab/peaks.cpp) checks four midpoint directions, then the eight adjacent neighbours and distances 2 through 16 along the same eight rays. All tests respect both endpoints of the move. It uses the same grid for every price read. The [measurements](out/odd-v22/profile.txt) include the full intermediate counts.

| Ranks | Tight candidates | After four midpoint tests | After eight rays |
|---|---:|---:|---:|
| 193–195 | 49,948,528 | 8,430,405 | 110,941 |
| 196–198 | 51,512,237 | 9,070,961 | 127,733 |
| 295–298 | 117,079,419 | 19,351,206 | 283,732 |
| 453–458 | 277,028,892 | 46,347,544 | 745,071 |

These are external profiling results. The program still scans candidates and checks their payments. The smaller survivor counts omit the cost of proving the deletions. The first block already has its separate full board proof. For future blocks one needs to certify the dominance of an entire region by a displacement or a price bound, with exact coverage of the region. A list of surviving points alone would prove nothing about omitted points.

## Uniform results and six individual ranks

* At $t=9$, [SlabBalance](lean/Odd/SlabBalance.lean) obtains an extra $2(r-z)^2-2r$ in the endpoint payment when the outgoing excess $w=1$ and $p+q<100$. Completing three squares with slope $27/200$ proves the joint reserve for $r\ge400$. [SlabPayment](lean/Odd/SlabPayment.lean) keeps the outgoing excess in all three stopping conditions. After scaling by $r(r+1)/4$, the available nonnegative allowance uses $14r-25-x-z$, $(d-2x-z-26)/2$ and its reflection. The previous constants were 26 and 27. [SlabCycle](lean/Odd/SlabCycle.lean) applies the two endpoint estimates in the six-layer argument. [SlabTail](lean/Odd/SlabTail.lean) transports them to the normalized surface.
* Write $s=r-1/3$. The new sum and side requirements are $(14-U)s\ge61/3$ and $(27/2-W)s\ge13$. The frozen surface has $U=13.95500186514$ and $W=13.47142489549$. At 455 the sum test passes and the side test fails. At 456 both pass. [SlabUniform](lean/Odd/SlabUniform.lean) proves `E612.Odd.Cross.Strip.Mesh.Beam.Tooth.high9` for $r\ge456$ after checking 13,194 triangles in 18 pieces, with 1,966 exposed directed edges before final cancellation. This adds 19 answers to v21.
* At $t=8$, [SlabEight](lean/Odd/SlabEight.lean) retains $w\ge1$ and uses two tangents for the quadratic term, split at 40. This improves the short-cycle loss from 16 to $27/2$ for ranks at least 80. [SlabOct](lean/Odd/SlabOct.lean) requires $(12-U)s\ge27/2$, with $U=11.84239893204$. This test fails at 85 and passes at 86. [SlabOctVerified](lean/Odd/SlabOctVerified.lean) proves `E612.Odd.Cross.Strip.Mesh.Beam.Tooth.high8` for $r\ge86$ using 4,748 triangles in seven pieces, with 786 exposed directed edges. This adds three answers.
* The tests check both threshold calculations in exact arithmetic. They only constrain these surfaces. In particular, numerical difficulties in the search at 85 do not imply a negative graph answer. Some rounded heights at 86 needed unit adjustments before exact verification. The [encoder](lean/tools/odd/slab/encode.py) regenerates the Lean sources from [frozen vertices at 86](lean/tools/odd/slab/octagon.json) and [456](lean/tools/odd/slab/crest.json). Both use scale $10^{11}$. The kernel checks local faces, joins, directed edge cancellation and the final boundary. No floating-point calculation enters a proof.
* [SlabBroad](lean/Odd/SlabBroad.lean) enlarges the verified radius $d+U$ from 1023 to 2047 using 12-bit coordinates. [SlabLow](lean/Odd/SlabLow.lean) covers $t=8$ at 42–44 and $t=9$ at 38–40. The cropped C11 tables use cutoffs 25 and 29 respectively. The kernel checks all retained entries and the analytical tail. The two successful stages took 251.477 and 603.948 seconds.

## Reproduction

Use a clean checkout of this commit or extract the complete v22 source ZIP. Start at the repository root. The cloud used Linux x86-64, Lean 4.37.1, the locked Mathlib, g++ 14.2 with C++17 and Python 3.12. Use the pinned Lean toolchain, Python 3.10 or newer with assertions enabled, and a C++17 compiler. The build scripts need no numerical optimizer.

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v22.sh --prepare
bash tools/odd/build-v22.sh
bash tools/odd/audit-v22.sh
bash tools/odd/replay-v22.sh
~~~

**Default `lake build` omits the classification.** After preparation the named build is `LEAN_NUM_THREADS=1 lake build OddSlab Odd.SlabLeaders`. The second target imports the theorem module and includes both additional reductions. The audit validates inputs, recomputes the query inventory and generated partitions, runs `lake env lean OddSlabTests.lean` and checks every listed transitive axiom report. The replay script runs `lake env leanchecker --verbose` on the v22 modules only. For staged replay pass one of `board`, `small`, `crest`, `bridge`, `peaks` or `leaders`.

**Invalidate the project cache after any change of binary input.** Lake does not watch the files read by `WeaveLoad`, `CreditLoad` and `SlabLoad`. For a cache of uncertain origin or changed inputs, restore the matching tracked files and move any stale generated directories under `lean/.lake/{weave,atlas,beam,anchor,slab}` aside. Then run from `lean/`

~~~sh
bash tools/odd/build-v22.sh --fresh
bash tools/odd/audit-v22.sh
bash tools/odd/replay-v22.sh
~~~

The first script prepares missing files, refuses a checksum mismatch and calls `lake clean erdos612full` before the named build. This invalidates this project's compiled outputs and keeps its dependencies. Never treat an old compiled reader as evidence about another binary. The sources alone suffice. The release archives are an optional shortcut.

### File inventory and retrieval

The [binary manifest](lean/tools/odd/slab/binary-inputs.csv) gives the root-relative path, exact size, SHA-256, consumer, group and provenance of every input. The [extraction manifest](lean/tools/odd/slab/extraction.json) records archive names, sizes, digests and expanded counts. There are no irreplaceable binaries to obtain outside a full checkout.

| Group | Files | Expanded bytes | Method |
|---|---:|---:|---|
| credit | 12 | 84,281,624 | tracked, also regenerated by `anchor/tracked.py` |
| weave | 4 | 533,839,914 | `weave/prepare.py` |
| atlas | 10 | 64,757,660 | `atlas/credit.py` |
| beam | 18 | 170,738,946 | `beam/compact.py` |
| anchor | 14 | 207,123,233 | `anchor/prepare.py` |
| slab | 7 | 140,096,823 | `slab/prepare.py` and `slab/small.py` |
| reserve | 2 | 19,474,408 | tracked upstream compressed data, also reproducible by `anchor/tracked.py` |

The 65 direct Lean inputs total **1,200,838,200 bytes**, including 1,116,556,576 generated under `lean/.lake`. Including the two upstream files gives 1,220,312,608 bytes. The seven optional ZIP archives total 171,399,664 bytes and each is below 2 GiB. Six use their unchanged v21 names. The new `erdos-612-ii-v22-slab.zip` has 16,147,471 bytes. Ordinary Git blobs stay below 100 MiB.

For optional prebuilt inputs, use `python3 tools/odd/slab/archives.py DIR` from `lean/` to validate the complete set, then extract the seven files named in the JSON with `unzip -n` at the repository root. The credit and reserve members duplicate tracked files. For just the new archive, extract it with `unzip -n` in a clean source root and let `build-v22.sh --prepare` reconstruct and verify all groups. The script `archives.py NEW_DIR --create` reproduces the seven archives after preparation. The recorded DEFLATE version fixes the compressed checksum. File checksums always refer to uncompressed bytes.

Further checks from `lean/` are available separately.

~~~sh
python3 tools/odd/slab/inputs.py
python3 tools/odd/slab/prepare.py --check
python3 tools/odd/slab/small.py --check
python3 tools/odd/slab/query.py --check
python3 tools/odd/slab/query.py 85 8
python3 tools/odd/slab/query.py 86 --d 2056
python3 tools/odd/slab/query.py 193 9
python3 tools/odd/slab/query.py 196 9
python3 tools/odd/slab/query.py 456 --d 12303
node tools/odd/slab/check_ui.mjs
python3 tools/odd/slab/profile.py
python3 tools/odd/slab/probe.py --extra
~~~

The optional page regression uses Node 18 or later. The more expensive `bash tools/odd/regenerate-v22.sh` recomputes direct inputs including earlier releases. For historical external verification use `python3 tools/odd/weave/reproduce.py --block 8 45 85`, `python3 tools/odd/weave/reproduce.py --block 9 41 192` and `python3 tools/odd/strip/blocks.py --rank 196` or its `--all` option. The earlier exhaustive external computations were retained. The v22 proof does not take their verdicts as axioms.

## Capacity, verification and next steps

The [storage record](out/odd-v22/space.txt) starts at 207,695,872 free bytes on a shared 32 GiB filesystem. The repository itself occupied about 21 GiB. Thirteen scratch copies of source ZIPs had both private archive receipts and exact, byte-for-byte reproductions by Git from preserved commits. Removing those duplicates increased free space to 2,059,972,608 bytes. After the first stages, 51 transient v22 Lake argument files were compressed losslessly from 341,430,012 to 15,035,739 bytes. Compiled modules, proofs, checkpoints and graph inputs were retained.

The [incremental builds](out/odd-v22/build.txt) include a final successful named build with 21,879 jobs including the cached dependencies. The 95 new compiled modules occupy 813,484,856 bytes in `.olean` files, of which 637,016,880 are six C11 modules. The [audit](out/odd-v22/audit.txt) checked 109 transitive axiom reports and 51 examples in 43.281 seconds. Its allowed set was `propext`, `Classical.choice` and `Quot.sound`. The [reconstruction checks](out/odd-v22/regenerate.txt) compare the seven new inputs byte for byte, check all seven ZIPs, regenerate the new archive identically and extract its contents. A fresh full historical compilation was not repeated.

The [replay log](out/odd-v22/replay.txt) lists successful `leanchecker` runs for the new modules. During development an earlier bridge script was edited while Bash was still reading it. That script exited with a parse error after invoking its checkers. The final bridge uses one complete invocation and the log counts only the successful rerun. The 27 successful replay invocations sum to 4,896.829 seconds, with peak child RSS of 6,052,488 KiB. Timings in all logs are per command. Stages overlapped on four CPUs and 16 GiB of memory. The RSS measurement is the largest child process, excluding any simultaneous jobs. Serial execution is advisable on a small machine.

The current obstacle has two parts.

1. The 193 remaining C11 proposals have 43,449,993,636 bytes of original payload and 31,164,020,568 external tests. At cutoffs 25 and 29 the 2047 radius alone allows 40 more ranks at $t=8$ and 35 at $t=9$. Satisfying the radius test does not establish the certificate. Representing just those 75 crops by the present literal layout would require about 18.94 GB before headers and other build files. The other 118 exceed the radius. A follow-up should reconstruct coordinates algebraically and encode the triangular regions without square padding, or replace whole ranges by a uniform proof.
2. The 67 outstanding blocks correspond to 48,436,190 old diagonal batches. Their v20 symmetric tapes occupy 423,136,360 bytes, within the 676,217,206 bytes for all 83 original tapes. These are external proposals distinct from Lean inputs. The first board proof avoids the old batch format. The current packed implementation still requires $b\le205$ and directly fits only the next three recorded intervals through rank 204. In 37 remaining blocks the full coordinate range exceeds 12 bits. Ignoring word constraints, just storing the three square literals for all 67 would need 12,282,634,980 bytes. This projection excludes verification overhead. A larger disk alone would not resolve the word bounds.

A concrete next target is 196–198. Partition the legal tight points by displacement, certify the winning price comparison on each region with `cover_iff`, and prove coverage before testing the residual points. Keep one common price origin across region boundaries. The rank-independent reduction does not by itself provide this compressed certificate. The inventory above remains unchanged by the probe.

Related work includes [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for $r=2$, [Chen–Chen](https://arxiv.org/abs/2609.03346) for sufficiently large degrees and [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite searches. See [v21](PART-II-V21.md) and its antecedents for the inherited reductions. No priority claim is made for earlier results.
