# Erdős 612(ii) · Partial table v13

Astra Max generated these results and supplied the verification logs. This update extends [v12](PART-II-V12.md) and concerns part (ii) only. The explicit classification remains incomplete.

## Results

For integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$ the assertion is that there exists a real $C$ independent of the finite simple connected $K_{2r+1}$-free graph $G$ of **minimum degree exactly $d$**, such that
$$
\operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C.
$$
The necessary condition remains the following rule.

~~~text
r = 2  or  t ≤ 9  or  (t = 10 and (r ≤ 9 or r = 12))
or (t = 11 and r ≤ 15) or (r ≤ 7 and t ≤ 13) or (r ≤ 6 and t ≤ 14)
or (r ≤ 4 and t ≤ 16) or (r ≤ 3 and t ≤ 21).
~~~

The rule is sufficient outside the 5,287,194 positions marked external or unknown below, by [Prism.original](lean/OddPrism.lean). There is also a theorem for sufficiently large orders. No monotonicity across $t$ or $r$ is used. At $r=10,11$ the answer is false for $t=10$ and true for $t=11$.

These counts refer to the fixed v10 set of **6,906,875** positions, starting at $r=19$. Every evaluated position in this set is positive. The reader uses the earlier unconditional rule outside it.

| $t$ | Kernel proof within v10 | External integer check only | Unknown | Unknown count |
|---|---|---|---|---:|
| 6 | 19–31 | 32–80 | none | 0 |
| 7 | 19–23 | 24–278 | none | 0 |
| 8 | 19–23 and 295634–462871 | 24–160 and 15180–295633 | 161–15179 | 15,019 |
| 9 | 19–23 and 4991304–6443718 | 24–160 and 133482–4991303 | 161–133481 | 133,321 |

* **1,619,681 kernel proofs by position** include the 28 earlier individual results and **1,619,653** positions covered by two new unconditional theorems. These proofs use new witnesses derived from the same height surfaces. They do not certify the v12 R12 byte streams.
* **5,138,854 external only** consist of 578 individual C11 checks and 5,138,276 positions with R12 interval checks, after subtracting overlap with kernel proofs. [Prism.with_certificate](lean/OddPrism.lean) requires the precise witness predicate at such positions. The Lean proof of this implication and the integer checks of the proposed data are distinct.
* **148,340 unknown** remain from 155,298 in v12, a decrease of 6,958. No numerical approximation or failed search was used as an answer. The exact finite decision procedure from the earlier work still applies pointwise.

[PrismInventory](lean/Odd/PrismInventory.lean) proves these cardinalities and the two classification statements. [PrismQuery](lean/Odd/PrismQuery.lean) verifies the forward and inverse index, exact missing-data predicate, and the mathematical meaning of each reported answer. The files and Python and JavaScript readers have separate consistency tests.

## Kernel proof for the two intervals

The proof uses the reduction through [Scalar.width_iff](lean/Odd/ScalarWord.lean) and its earlier implication for the pair relaxation. For consecutive positive widths $x,y,z$ and excesses $u,w$, use $x+y+z=d+w$ and $xw+yu\le2ruw$. The pair inequality is necessary in the reduction. A proof that no deficient relaxed word exists suffices. A bad relaxed cycle alone gives no graph counterexample.

The expensive operation in R12 is the comparison with every directed neighbour and every possible intermediate triangle. Instead, impose two ranges on each local label. These imply all the neighbour inequalities by transitivity. The height chart, grid of side 2848, closed admissibility mask, hexagonal averaging and the scalar gates from the previous work still apply.

Write $B=(36-t)33423$, $C_w=\text{Joint.Spec.credit}(w)$, $Y=B+C_w$, $\delta=w-t$ and $S=65536+\text{slope}$. On a triangle with coordinates $(i,j,k)$ let $g$ denote its middle label and $c=\delta S$. For $1\le w<36$ with $\delta\ne0$ use the following parameters.

| $t$ | Reach $J$ | $b$ | $\lambda_0$ | $p$ | First $r$ | Binding pair |
|---|---:|---:|---:|---:|---:|---|
| 8 | 1160 | 105000 | 200 | 76000 | 295634 | (29,1) |
| 9 | 13200 | 131000 | 220 | 64000 | 4991304 | (29,2) |

Take $\lambda=\lambda_0$ for $\delta<0$ and zero otherwise, $z=(k-i)\lambda$, and
$$
 M=\left\lfloor\frac{3JC_w}{2|\delta|}\right\rfloor+\operatorname{sgn}(\delta)b-100-\lambda,\qquad
 W=\begin{cases}Y+M-33423\delta & \delta<0,\\
 \max(2M,Y+M-p\delta) & \delta>0.
 \end{cases}
$$
For each enabled target the two primary tests are
$$
 2g\le W+z,\qquad 2Y+z\le 2g+2c+W.
$$
For $\delta<0$ or $W>2M$ also require
$$
 W+z\le2g+2M,\qquad 2g+2c+W\le 2Y+2M+z .
$$
In the negative case the supplementary bounds follow from $S\ge33423$. The ranges survive reflection $g\mapsto\max(0,Y-g-c)$ with $z\mapsto-z$ and the maximum used to assemble cyclic witnesses. [PrismWindow](lean/Odd/PrismWindow.lean) proves these operations, including the clamp.

In a fixed row $z=(l+j-2847)\lambda$ varies by at most $2\lambda$ across the allowed two steps. Let $v$ be the source label. The local edge inequality $v-g+C_w\le c$ and the ranges at both ends imply
$$
 v-g'+C_w-(M+\lambda)\le\min(c,c').
$$
For the forward case $W=2M$, use $v\le B$ and $g'\ge0$. This is [Prism.couple](lean/Odd/PrismLink.lean). [PrismLine](lean/Odd/PrismLine.lean) uses the existing coupled sliding sum, and [PrismClaim](lean/Odd/PrismClaim.lean) pays the row fees, sums over the hexagon and excludes a deficit. The global bias is $\lfloor 2b\cdot8544\,\mathrm{area}/(3J)\rfloor$. The [plan checks](lean/Odd/PrismPlans.lean) include all distances, admissibility gates, rounding and displacement inequalities. The $w=t$ case still has the local transfer check and zero displacement. The existing $w\ge36$ estimate uses the budget and slope floor.

### Data checked in Lean

[PrismCore](lean/Odd/PrismCore.lean) checks the existing packed pair comparisons, fine interpolation and the new bounds in 35 lanes of 24 bits each. [PrismPack](lean/Odd/PrismPack.lean) proves the extraction bounds. Above $\delta=18$ it uses $18S+(\delta-18)33423\le\delta S$ in the lower test. The plan checks exclude any enabled upper test needing the truncated value. The proof covers the boundary of every dyadic leaf, ties between coordinates and the full permutation orbit.

The generator [prism.cpp](lean/tools/odd/prism.cpp) uses the older `joint8.txt` and `joint9.txt` to propose corrections. [prism_data.py](lean/tools/odd/prism_data.py) converts them to deterministic natural number literals and proof blocks. Lean checks the actual witnesses with `decide +kernel`. The implications use the earlier certified height vertices and the two `Joint` table theorems, the new `Prism.T8.allRows` and `Prism.T9.allRows`, and [Prism.uniform](lean/Odd/PrismLink.lean). The final [interval theorems](lean/Odd/PrismIntervals.lean) have just a lower bound on $r$ as input.

| $t$ | Roots | Checked leaves | Independent part modules | New v10 positions |
|---|---:|---:|---:|---:|
| 8 | 5370 | 80375 | 40 | 167238 |
| 9 | 5370 | 96269 | 47 | 1452415 |

The 87 part files use 112,364,141 source bytes. The [per-module timings](out/odd-v13/timings.csv) give a median 70 seconds to build one part and 65 seconds to replay it in this run. The ranges were 15–252 and 14–253 seconds, respectively. These are elapsed times rounded down to seconds with other tasks sharing the machine. The jobs overlap.

## Further analysis

[Prism.Balance.verified](lean/Odd/PrismSkew.lean) proves a second sufficient condition. In the R12 crossing test replace $\min(c,c')$ by $\min(c-Z,c'+Z)$ with $Z\ge0$ fixed for the row and target excess. The reserve still has to work at **every** intermediate position. For a displacement of $k$ ticks, cut $j$ uses $j$ far and $k-j$ near derivatives. Thus the new terms sum to $8544 Z\sum_{j=0}^{k-1}(2j-k)=-8544kZ\le0$. [PrismBalance](lean/Odd/PrismBalance.lean) proves the cancellation, and [PrismAdjusted](lean/Odd/PrismAdjusted.lean) uses it in the reserve argument. This is a proved implication. Trials with shifted endpoint prices at $J=320$ and $340$ did not contribute entries. The unshifted R12 checks below use a separate search.

A different obstruction is independent of the redistribution. [Prism.rank_obstruction](lean/Odd/PrismObstacle.lean) proves that any safe plan with $t=9$ and a `Joint.Sheet` with the existing height function satisfies
$$
 576\,\mathrm{rank}>216384\,J+2323232.
$$
The proof needs just three particular slopes. If the mask admitted value 6336 for $(u,w)=(15,2)$, local transfers at $(j,l)=(124,971),(485,4475),(2237,249)$ with $(u,w)=(15,2),(2,8),(8,15)$ would telescope. The kernel evaluates the three rises to 63712, 53130 and 79766. Their signed sum is $-445984-53130+478596=-20518$, while the sum of the credits is nonnegative. The two remaining transfers are already admitted by the limiting mask. The scalar gate and the lower bound on the offset now give the claimed strict inequality. In particular $J=350$ forces rank at least 135517. At the final reach $J=340$, it forces rank at least 131761. This holds independently of the reserve array, the choice of the credit parameter and both endpoint prices, as long as the stated local transfer and safety conditions hold. The three transfers are in an inflated mask. Simultaneous realisation by five widths has not been assumed.

The result explains why lowering the start in the old masks failed even on unit triangles. The older [Reserve.barrier](lean/Odd/ReserveBarrier.lean) also rules out $J\le325$ in its narrower setting. Neither statement rules out a different height function, a smaller reach with a different transfer condition, or a proof using the full five-width constraints.

## New external data

The ordinary R12 checks of [v12](PART-II-V12.md) succeed with smaller reaches. The old chart and its credit parameter are unchanged. The integer quotients of the bias stay at 235 and 22. [PrismReach](lean/Odd/PrismReach.lean) checks the scalar plans and connects each `Reserve.Valid` premise to the original graph statement.

| $t$ | $J$ | First $r$ | Limiting gate | Sparse reserve entries | Local tests | Directed tests |
|---|---:|---:|---|---:|---:|---:|
| 8 | 46 | 15180 | row span | 415 | 255420654 | 1488603962 |
| 9 | 340 | 133482 | (2,4) | 679 | 251372630 | 1464333124 |

The same module proves scalar optimality within these two masks. Write $H$ for the offset and $R$ for the starting rank. For $t=8$, row width and the gate for $(1,3)$ force
$$
8544(2J+36)<72R+3H,\qquad 9247H+25632J<216R.
$$
At $J=46$ the smallest allowed $H=220$ gives $R=15181$. Raising $H$ to 226 gives $R=15180$. The two inequalities preclude any further gain for $J\ge46$. For $t=9$, the gate for $(2,4)$ uses 1690 as the first excluded multiple of two. Since $H\ge3J+79$, this implies
$$
70230J+949422<186R.
$$
This lower bound is attained after rounding at $J=340$. Thus the two thresholds are minimal among safe plans using the respective fixed specifications and at least the selected reaches. These facts concern the scalar tests only. They do not imply a transition in the graph problem. The [integer calculator](lean/tools/odd/prism/limits.py) prints the gates independently of the proof.

The search reused previously successful reserves. When relaxation followed a costly cycle or a path exceeding the label budget, the path gave an inequality in the reserve variables. For a crossing, a new variable was bounded by the reserves on all possible intermediate cells. I used mixed-integer optimisation to propose small changes and restarted from the last proposal when needed. No infeasibility result from this search is used as a proof. The two sparse lists in [tools/odd/prism](lean/tools/odd/prism/) suffice for deterministic regeneration without the optimiser. The original [standalone verifier](lean/tools/odd/credit/verify.cpp) checks the expanded labels and reserves on all 8,111,104 fine triangles for each surface. See the [external transcript](out/odd-v13/external.txt).

The C11 batch starts at 129 in each column. Every accepted new row passed the integer verifier in `catalog/check.hpp`. [certificates.csv](out/odd-v13/certificates.csv) includes 606 rows with the original 28 kernel overlaps, deterministic fields, fingerprints and wall times. The new batch contains 64 rows with 15,066,031,840 transfer checks. Timings include contention with Lean and are excluded from reproduction comparisons. For one pair C11 uses $4(3rt)^2+U(R+1)(R+2)/2$ bytes before workspace, with $R=d+U$ and $U=39$ here. Even at $r=100000$, $t=9$, just the corrections would take over 140 TB. No large square-array sweep was attempted.

## Reproduction

Use the repository's pinned toolchain from the `lean/` directory. The Lean proof imports the data modules directly. No C++ compiler, optimisation package or Python step is required to build the Lean theorems. A fresh checkout first needs the historical Lean dependencies and enough storage for all earlier versions. On a four-core machine with 16 GiB of RAM, use one Lean thread per process.

~~~sh
cd lean
export LEAN_NUM_THREADS=1
lake build
bash tools/odd/audit-v13.sh
bash tools/odd/replay-v13.sh
~~~

For automatic staging, run `python3 tools/odd/prism/stage.py --jobs 3` before the default build. For a smaller run use `python3 tools/odd/prism/stage.py --t 8 --parts 39 39`, which was tested here. To bound the work per invocation or resume manually, build and replay the individual data modules first. Lake caches the completed targets. For instance, `lake build Odd.PrismT9Part0` checks a single part and `lake env leanchecker --verbose Odd.PrismT9Part0` replays it. The corresponding part numbers are 0–46 for 9 and 0–39 for 8. Finish with the default build. `bash tools/odd/build-v13.sh` runs that build and collapses the repeated historical module-import message. The `--small` replay option omits all data parts and the two table aggregators. Use `--base` or `--final` to select just the general modules or the last five modules.

External tests require Python 3.10+, a C++17 compiler and, for the optional offline page test, Node 18+.

~~~sh
python3 tools/odd/prism_data.py 8 --check
python3 tools/odd/prism_data.py 9 --check
python3 tools/odd/prism/reproduce.py --links
python3 tools/odd/prism/reproduce.py --row 160 8
python3 tools/odd/prism/reproduce.py --row 160 9
python3 tools/odd/prism/reject.py
python3 tools/odd/prism/query.py --check
node tools/odd/prism/check_ui.mjs
~~~

Use `--new` on the reproduction script for both new batches and changed intervals, `--all` to include the earlier C11 rows or `--block 9 129 160` for a single batch. Omit `--check` on `prism_data.py` to regenerate the Lean data sources.

### Lookup

Open [consulta.html](out/odd-v13/consulta.html) locally or run the following commands from `lean/`.

~~~sh
python3 tools/odd/prism/query.py 4991304 9
python3 tools/odd/prism/query.py 200000 9
python3 tools/odd/prism/query.py 500 9
python3 tools/odd/prism/query.py 10 --d 290
python3 tools/odd/prism/query.py 10 --d 319
~~~

The first three report kernel, external and unknown. The final two give false and true. [intervals.csv](out/odd-v13/intervals.csv) lists 14 contiguous ranges in column order, and [catalog.json](out/odd-v13/catalog.json) records their counts, offsets and digests. The three 863,360-byte bit planes use bit $i\bmod8$ of byte $\lfloor i/8\rfloor$. Read `known.bits` first. Zero means no answer, stored as an empty CSV value and JSON null. Among known entries, `positive.bits` gives the truth value and `kernel.bits` identifies unconditional proofs. The padding bits are zero.

### Checks performed

* The [incremental default build](out/odd-v13/build.txt) completed 20,363 jobs. The [axiom audit](out/odd-v13/audit.txt) checked 61 transitive reports against `propext`, `Classical.choice` and `Quot.sound`, together with 71 examples. [Independent replay](out/odd-v13/replay.txt) covers all 113 new library modules. The [data parts](out/odd-v13/stage.txt) were replayed as they finished, and the final transcript combines the successful runs.
* Both sets of packed Lean proofs were regenerated and compared with the files on disk. Both R12 files were checked and regenerated from their sparse reserve inputs. The [negative controls](out/odd-v13/negative-controls.txt) test removal of reserves and corruption at $w=t$. The C11 endpoint probes use the standalone rechecker. The readers were checked against the complete three-level inventory, including invalid degrees and nonmonotone cases.
* No fresh rebuild of the historical dependencies or second full sweep of the C11 rows was performed. Only repeated warning messages were compacted in the local Lake cache, with compressed backups kept separately. The cloud machine had four CPUs and 16 GiB of memory. No build products are included.

## Prior work

See [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite search. [Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) proved the $r=2$ case. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) discusses a separate build and bridge. No claim about acceptance of that PR is made here. [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) gives earlier negative results for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, intersected here with the admissible degrees. See [v12](PART-II-V12.md) and the preceding reports for credits and the earlier proof chain.
