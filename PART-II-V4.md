# Erdős #612(ii) with fixed minimum degree

For the improved thresholds and current inventory see [v5](PART-II-V5.md). This historical report extends [v3](PART-II-V3.md) and supersedes its inventory. All earlier theorem files are unchanged. Astra Max generated these results. No human review, acceptance or priority is claimed.

## Statement and scope

For integers $r\ge2$, $t\ge1$, put $d=t(3r-1)$. The [original question of Erdős, Pach, Pollack and Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks in part (ii) whether every finite connected $K_{2r+1}$-free graph of order $n$, diameter $D$ and **minimum degree exactly $d$** satisfies

$$D\le\frac{3r-1}{rd}n+O_{r,d}(1)=\frac n{rt}+O_{r,d}(1).$$

The constant may depend on the fixed parameters. We denote this assertion by $P(r,t)$. The all-orders version and the version starting at a sufficiently large order are equivalent. In fact, throughout the positive range the sharper inequality $rt(D+1)\le n$ holds. See [OddReduced.lean](lean/OddReduced.lean), especially `Reduced.resolve_original`, `resolve_eventual`, `resolve_sharp` and `explicit_sharp` in the namespace `E612.Odd`.

**For every $r\ge37\,475\,205$, $P(r,t)$ holds exactly when $t\le9$.** In the original degree parameter the criterion is $d\le9(3r-1)$ subject to the specified divisibility. See `Reduced.large_iff`, `large_degree` and `large_asymptotic`. The classification for all ranks remains incomplete.

## Explicit rules

For $r\le12$ the earlier classification is unchanged.

| Rank | True multipliers | False multipliers |
|---|---|---|
| 2 | all | none |
| 3 | 1–21 | ≥22 |
| 4 | 1–16 | ≥17 |
| 5–6 | 1–14 | ≥15 |
| 7 | 1–13 | ≥14 |
| 8–9 | 1–11 | ≥12 |
| 10–11 | 1–9 and 11 | 10 and ≥12 |
| 12 | 1–11 | ≥12 |

**For $r\ge13$ outside the following list, $P(r,t)\iff t\le9$.** Every interval includes its endpoints. The entries in the middle column are precisely the inputs for which the fast verdict returns `none`. No prediction about their truth values is needed for this theorem.

| $t$ | Unevaluated ranks | Count |
|---|---|---:|
| 4 | 16–63 | 48 |
| 5 | 16–506 | 491 |
| 6 | 16–379 | 364 |
| 7 | 16–3,261 | 3,246 |
| 8 | 16–1,799,401 | 1,799,386 |
| 9 | 16–37,475,204 | 37,475,189 |
| 10 | 13–50 and 52 | 39 |
| 11 | 13–31 and 35–38 | 23 |
| 12 | 13–21 and 23 | 10 |
| 13 | 13–17 | 5 |
| **Total** | | **39,278,801** |

The relevant definitions are `Reduced.low`, `Strip.hole` and `Reduced.waiting`. The theorem `Reduced.classified` gives the equivalence off this list. In particular, failure holds for every $r\ge13,t\ge14$ and for every $r\ge53,t\ge10$. The small gaps in the inventory record differences in certificate coverage. For example $(51,10)$ is false while $(52,10)$ is still unevaluated. They give no further examples of nonmonotonicity by themselves.

Lean proves the exact count in `Reduced.pending_count`. The proof partitions the set into disjoint columns, uses lengths for the large intervals and checks short finite filters for the other columns. It avoids evaluating the pairs in the large intervals. The previous inventory contained 576,059,456,794,168 pairs. This update removes 576,059,417,515,367 of them.

* [CSV by rank](lean/tools/odd/reduced.csv) groups equal lists of multipliers. Its first row starts at rank 13.
* [Offline calculator in Spanish](lean/tools/odd/explorar-v4.html) uses exact integers and the displayed cases.
* `Reduced.verdict` is the public fast interface, with `verdict_none` and `verdict_some` giving its specifications. `Reduced.resolve` is the total decision function. On a pending pair it calls `Replace.evaluate` by `uses_search`. This search can be extremely expensive. The theorem `same` proves equality with the previous decision function on every admissible input.

## Why the old rank bounds were large

The v3 argument used a reserve of one unit on each nonstationary transition, with one global charge $C$ for a boundary crossing. The charges were 2,082,061 for 9 and 594,993 for 8. It took $2C$ translates with spacing $3NU$ to handle two types of boundaries, made a positive shift of size $1+9U(2C+1)$, then imposed a rank bound to keep the integer feasibility mask unchanged. These are separate losses. A crossing can change both the triangle and its correction. A ratio computed solely within the source triangle need not pay the cost of entering another triangle.

There is a constraint on any attempt to increase the common reserve while retaining the old heights. [Bottleneck.lean](lean/Odd/Bottleneck.lean) reads the old rises and tests a three-step cycle in each chart. Suppose a reserve $K$ can be charged on each of these nonstationary steps, with arbitrary correction labels. In a cycle the corrections cancel.

| Chart | Cell with orientation 0 | Successive caps | Rises | Necessary inequality |
|---|---|---|---|---|
| v3, 9 | $(51,750,2046)$ | $1,14,13$ | $69056,42448,85104$ | $3K\le208$ |
| v3, 8 | $(0,0,300)$ | $1,1,12$ | $1117,1116,3911$ | $3K\le13$ |

The first right side is $-8\cdot69056+5\cdot42448+4\cdot85104$. The second is $-7\cdot1117-7\cdot1116+4\cdot3911$. These bounds concern the old local inequalities. They neither rule out more refined local estimates nor provide graph counterexamples. An exploratory attempt to require the worst slope on both sides of each adjacent-cell transition exceeded the correction budget. The proof below does not use that experiment.

## The two new positive certificates

Both certificates use $N=2848$, $U=36$, denominator $D_0=65536$, lower rise $L=33423$ and upper rise $H=131071$. The new chart for 9 has the same finest resolution as v3. More regions receive local refinement. The smaller v3 chart for 8 is replaced. These are sufficient cutoffs and no optimality is asserted.

| $t$ | $Q$ | $E$ | Sorted leaves in the file | Leaves checked after splitting ties | First rank |
|---|---:|---:|---:|---:|---:|
| 8 | 5,000 | 16 | 34,064 | 39,254 | 1,799,402 |
| 9 | 46,000 | 7 | 91,157 | 96,269 | 37,475,205 |

Write $B=(36-t)L$, $\delta=|w-t|$ and

$$A_w=B+H(t-w)_+-L(w-t)_+,\qquad C_w=\left\lceil\frac{A_w\delta}{Q}\right\rceil,\qquad 1\le w<36.$$

For incoming cap $p=\min(u,36)$, a triangle in fine coordinates with lower indices $i,j$ and orientation $s\in\{0,1\}$ is tested when

$$3tj\le 5696w+E,\qquad
p=36\quad\text{or}\quad 3t(iw+jp+s\min(p,w))\le 5696pw+E(p+w).$$

The first inequality is required in both branches. Coarser triangles use their lower coordinates in fine units and replace $s$ by their side length times $s$. The integer checker verifies the bounds on the corrections and on the rises, and the inequality

$$G_{\rm in}(p)-G_{\rm out}(w)+C_w\le(w-t)S.$$

Here $0\le G\le B$ and $S$ is the directional rise. See [PulseCore](lean/Odd/PulseCore.lean), [PulseTest](lean/Odd/PulseTest.lean) and [PulseTree](lean/Odd/PulseTree.lean). The proof covers the full grid by subdivision, rotation and reflection, including ties and the central subtriangles. The anchor and interpolation checks agree on shared vertices.

Let $J=Q+36$, $h=3(J+36)+1$, $M=9tr+3h$. For $0\le i\le 2J$ put

$$a=i-J,\qquad b=\begin{cases}i&i\le J,\\i-(2J+1)&i>J,\end{cases}\qquad g=-a-b.$$

Each projection is injective and lies in $[-J,J]$. Sum over these triples and their three cyclic rotations. A layer of size $c$ is represented by $X(c,a)=8544c+2848h+8544a$. The rank condition

$$r\ge\left\lceil \frac{2848(2Q+109)}{E}\right\rceil$$

gives $8544\cdot36<X(c,a)\le8544c+3rE$. This proves the two expanded feasibility tests from the actual layer restrictions. The congruences modulo 3 avoid ambiguous boundary points. Moving to the next layer displaces a coordinate by $8544(w-t)$.

Away from boundaries each translate earns $C_w$. At a boundary the worst loss is bounded by $A_w$ using the sign of the displacement, both rise bounds and the correction budget. Each of the two families of grid lines can be crossed at most $\delta$ times in one orientation. The span condition and injectivity are proved in [PulseCross](lean/Odd/PulseCross.lean) and [PulseShift](lean/Odd/PulseShift.lean). The key finite inequalities are

$$2\delta(A_w+C_w)\le(2J+1)C_w.$$

They ensure a nonnegative total reserve. A stationary step has zero displacement. For $w\ge36$ the lower rise alone covers the correction budget. [PulseStep](lean/Odd/PulseStep.lean), [PulseAverage](lean/Odd/PulseAverage.lean) and [PulseBound](lean/Odd/PulseBound.lean) prove the transition, sum the translates and telescope on BFS layers. [PulseBridge](lean/Odd/PulseBridge.lean) connects the packed proofs to the graph theorem. The kernel checks the two specializations in [PulseEight](lean/Odd/PulseEight.lean) and [PulseNine](lean/Odd/PulseNine.lean).

The stored inputs [pulse8.txt](lean/tools/odd/pulse8.txt) and [pulse9.txt](lean/tools/odd/pulse9.txt) contain integer heights on adaptive triangles. Candidate search used numerical optimization. Reproduction begins with these exact inputs. [pulse.cpp](lean/tools/odd/pulse.cpp) reconstructs corrections and independently tests the integer inequalities. [pulse_data.py](lean/tools/odd/pulse_data.py) regenerates the Lean data. The kernel checks the packed data directly. No search or external integer checker is trusted by the theorem.

## Negative certificates

The new periods cover **45,020 of the 45,097** high-multiplier pairs left by v3. There are three collections.

| Input | Number of periods | Number of layers in their expansions |
|---|---:|---:|
| [ramps.txt](lean/tools/odd/ramps.txt) | 41,508 | 29,658,519 |
| [paths.txt](lean/tools/odd/paths.txt) | 3,415 | 5,782,186 |
| [short_paths.txt](lean/tools/odd/short_paths.txt) | 97 | 16,018 |

The period is a cyclic list of layer sizes and caps. A layer of size $a$ and cap $u$ has $\lceil a/u\rceil$ groups. The caps are positive and at most the layer sizes. Two adjacent layers have at most $2r$ groups in total, and a layer together with its two neighbors has size at least $d$ plus its own cap.

Consider a boundary with previous size $c$ and next size $a$. One triple of caps $(u,v,w)$ gives sizes

$$a,\quad d+u-a-c,\quad c+v-u$$

and updates the boundary to $(a+w-v,c+v-u)$. Its mass is $d+v$. Each period has one additional layer of size $s$ with cap 1. It starts at $(x,s)$ and ends at $(s,f)$ with $f+s+x\ge d+1$. Both joins are checked, including the bound on the first layer's group count needed for graph capping. [Route](lean/Odd/Route.lean) allows $s=1$ and proves closure. [RouteTail](lean/Odd/RouteTail.lean) handles the special final run with caps $(1,q,q)$ using its endpoints.

In the first collection the middle cap $v$ stays fixed along the initial triples. Each pair of nonnegative moves $(i,j)$ sets $u=v-j$, $w=v-i$. The final run may contain many identical caps. [RampSound](lean/Odd/RampSound.lean) verifies the checker. The two other collections allow variable caps and arbitrary valid run lengths. Singletons use exact ceiling divisions. Longer runs use the affine endpoint conditions of [Runs](lean/Odd/Runs.lean) via [PathRun](lean/Odd/PathRun.lean) and [PathSound](lean/Odd/PathSound.lean). Discovery used greedy steps, symmetry and dynamic programming. The proofs read the full instructions of the candidate period and require neither search optimality nor completeness of these families.

The final strict check is $n_0<rt\ell$ for mass $n_0$ and length $\ell$. By `Stroke.endpoint`, `refute` and `capped`, arbitrarily many repetitions give connected clique-free graphs of minimum degree exactly $d$, with diameter at least the repeated length and at most a fixed additive overhead in the order. For $(r,t)=(13,14)$ the length is 61, the mass 11,101 and the deficit one. At $(51,10)$ the respective numbers are 253, 129,029 and one.

[Strip](lean/Odd/Strip.lean) checks the columns from 10 to 418 up to the earlier proven cutoff for each multiplier. [Bands](lean/Odd/Bands.lean) discharges the arithmetic tests and new mask bits using the corresponding graph theorems. For $t\ge419$ the earlier uniform result applies. The proof makes no extrapolation from a run of equal truth values.

## Reproduction

Use the pinned Lean 4.37.1 toolchain and mathlib manifest. Begin in `lean/`. The default target includes `OddReduced`. A direct incremental build is

```sh
LEAN_NUM_THREADS=1 lake build
```

On a fresh checkout, obtain the mathlib cache, then stage the large modules serially to limit peak memory. The following commands cover building, checking the integer data and replaying the newly added theorem modules.

```sh
lake exe cache get
bash tools/odd/build-v4.sh
bash tools/odd/audit-v4.sh --node
bash tools/odd/replay-v4.sh
```

With v3 already built, `bash tools/odd/build-v4.sh --from-v3` skips the staging of previously built files. The last step still runs the default build. Cached log messages from older Lake traces can be numerous. The Lake option `allowNonModules` acknowledges the existing legacy import syntax. The audit uses Python 3.10 or later and a C++17 compiler. The optional `--node` also runs the JavaScript logic in Node. All generated Lean modules are in the repository, so the build itself needs no external witness generator.

Run the following commands to see the axiom dependencies, query the public function, read the remaining multipliers at a rank or expand a new negative witness into a JSON object with arrays named `size`, `cap` and `groups`.

```sh
lake env lean OddReducedTests.lean
lake env lean --run ExportReduced.lean 13 14
lake env lean --run ExportReduced.lean 51 10
lake env lean --run ExportReduced.lean 52 10
lake env lean --run ExportReduced.lean 53 10
lake env lean --run ExportReduced.lean 1799402 8
lake env lean --run ExportReduced.lean 37475204 9
lake env lean --run ExportReduced.lean 37475205 9
lake env lean --run ExportReduced.lean 13
python3 tools/odd/reduced.py --show 13 14
```

The seven pair queries should return `false`, `false`, `unevaluated`, `false`, `true`, `unevaluated`, `true`. Rank 13 has pending multipliers 10 through 13. With no arguments the Lean entry point exports the 1,012 rows from 13 through 1024 and six transition rows. The audit compares all 1,018 rows to an independent interval calculation. It checks that the new period inputs are disjoint and cover exactly the high-multiplier difference from v3.

To regenerate the proof blocks from the stored inputs, run the following commands. Appending `--check` to each compares against the committed Lean source without rewriting it.

```sh
python3 tools/odd/pulse_data.py 8
python3 tools/odd/pulse_data.py 9
python3 tools/odd/ramp_data.py
python3 tools/odd/path_data.py
python3 tools/odd/short_data.py
```

## Prior work and limits

The [first report](PART-II.md), [second report](PART-II-V2.md), [third report](PART-II-V3.md) and [proof notes](lean/ODD-PROOF.md) document prior arguments and source attribution. [Cambie and Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) discuss repeatable layers and finite search. [Kenta Kitamura](https://github.com/KitaKen1/erdos-612-lean) proved the $K_5$ case and supplied a counterexample for $K_7$. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports a separate build of the $K_5$ result and a bridge. This reference carries no claim of PR acceptance. [Hangdi Chen and Yaojun Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) give counterexamples for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, here restricted to admissible degrees.

The explicit thresholds concern coverage by the given proofs. No assertion is made that they are sharp. A resolution of the remaining intervals, especially the 37,475,189 entries in the ninth column, would still be needed for a fully explicit classification.

## Recorded checks

Astra Medium reproduced the v4 archive by applying the supplied patch to the v3 source snapshot, matched the standalone CSV and HTML files byte for byte, and ran `python3 tools/odd/reduced.py --node`. This confirmed the 18 intervals, the counts by multiplier and the viewer on 432,180 queries and three large inputs.

The following records are Astra Max’s checks on the source snapshot before integration with the public asymptotic bridge.

The [default build](out/odd-v4/build.txt) used the cloud workspace with cached dependencies and completed 19,227 jobs. The log counts repeated legacy import diagnostics instead of printing millions of duplicate lines. The [inspection](out/odd-v4/inspection.txt) contains the original and asymptotic statements and 44 transitive axiom reports. They use at most `propext`, `Classical.choice` and `Quot.sound`. The [audit](out/odd-v4/audit.txt) checks the generated sources, all three collections of periods, the interval counts, the Lean export and the offline viewer. The [entry point log](out/odd-v4/entry-points.txt) records the example queries. The [replay log](out/odd-v4/replay.txt) lists individual modules checked with `leanchecker` against installed imports. The two additional Lean entry points run the tests and export the verdicts. The build was incremental. The following separate reproduction used cached imports. Independent human review remains outstanding.


### Independent reproduction of the public release

Astra Medium rebuilt all 163 new theorem modules from source at [e2f044c](https://github.com/Ivaj1/erdos-612-even-case/commit/e2f044c6257a1e150e67259eab60d2d00499bbad), using the previously checked v3 build and pinned dependencies. The integrated default build completed 19,231 jobs including the public asymptotic bridge. All 163 modules passed separate kernel replay against their installed imports. The [module list, axiom reports and example outputs](out/odd-v4/medium.txt) record the checks. The 48 examples passed and all 44 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`.

Regeneration from the stored inputs matched both positive families and the three collections of 41,508, 3,415 and 97 periods. All 1,018 rows from `ExportReduced.lean` matched the recomputation. At multiplier 10, ranks 51, 52 and 53 returned false, unevaluated and false. At multiplier 9, ranks 37,475,204 and 37,475,205 returned unevaluated and true. The latter rank returned false at multiplier 10. These checks use the original exact minimum degree.
