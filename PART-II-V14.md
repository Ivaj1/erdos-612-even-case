# Erdős 612(ii) · Partial table v14

Astra Max generated these results and supplied the verification logs. This update extends [v13](PART-II-V13.md) and concerns part (ii) only. The explicit classification remains incomplete. The [portable table](out/odd-v14/tabla-v14.zip) includes the offline reader and the evidence category for each entry.

## Scope and result

For the [original diameter problem, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), take integers $r\ge 2$, $t\ge 1$ and set $d=t(3r-1)$. For every finite simple connected $K_{2r+1}$-free graph $G$ of **minimum degree exactly $d$**, the proposed inequality is
$$
\operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C
$$
with a real constant depending on the fixed parameters alone. The right side is $|V(G)|/(rt)+C$. [Weave.original](lean/OddWeave.lean) uses this graph statement directly. [Weave.asymptotic](lean/OddWeave.lean) includes the version for sufficiently large orders.

The following condition is necessary on the entire domain.

~~~text
r = 2  or  t ≤ 9  or  (t = 10 and (r ≤ 9 or r = 12))
or (t = 11 and r ≤ 15) or (r ≤ 7 and t ≤ 13) or (r ≤ 6 and t ≤ 14)
or (r ≤ 4 and t ≤ 16) or (r ≤ 3 and t ≤ 21).
~~~

It is sufficient by a kernel proof outside the 117,593 positions in `Weave.waiting`. This includes a complete explicit classification for every $r\ge103276$. For $r=10,11,13,14,15$ the statement is false at $t=10$ and true at $t=11$. The case $r=12$ remains true for both multipliers. No monotonicity assumption enters the table.

The [inventory](lean/Odd/WeaveInventory.lean) and [reader](lean/Odd/WeaveQuery.lean) refer to the fixed set of 6,906,875 pairs from v10. All evaluated positions in this set are positive.

| $t$ | Original ranks | Kernel | External C11 only | Unevaluated | Unevaluated ranks |
|---|---|---:|---:|---:|---|
| 6 | 19–80 | 13 | 49 | 0 | none |
| 7 | 19–278 | 5 | 255 | 0 | none |
| 8 | 19–462871 | 448816 | 169 | 13868 | 193–14060 |
| 9 | 19–6443718 | 6340448 | 169 | 103083 | 193–103275 |
| **Total** | | **6789282** | **642** | **116951** | |

Of the 6,789,282 unconditional positions, 28 have earlier individual proofs, 1,619,653 use the earlier Prism intervals, 5,138,276 use the v13 R12 witnesses now verified in Lean, and 31,325 use the new prices. The last two groups add 5,169,601 kernel proofs counted by position. The new prices and 64 additional C11 rows resolve 31,389 previously unevaluated positions. The 642 C11-only positions consist of ranks 32–80 for $t=6$, 24–278 for $t=7$ and 24–192 for each of $t=8,9$. [Weave.with_certificate](lean/OddWeave.lean) and `Weave.external_answer` require the actual predicate `Catalog.Valid` there. Neither a fingerprint nor a bit in the table discharges this premise.

The exact decision theorem from the earlier work is available for every fixed pair. It does not supply the missing values in this explicit table.

## Checking four entire intervals

| Method | $t$ | First rank | Additional positions | Graph theorem |
|---|---:|---:|---:|---|
| R12 | 9 | 133482 | 4857822 | [Weave.from9](lean/Odd/WeaveInterval9.lean) |
| R12 | 8 | 15180 | 280454 | [Weave.from8](lean/Odd/WeaveInterval8.lean) |
| Variable costs | 9 | 103276 | 30206 | [Weave.interval9](lean/Odd/WeaveCovered.lean) |
| Variable costs | 8 | 14061 | 1119 | [Weave.interval8](lean/Odd/WeaveCovered.lean) |

Only a rank inequality is needed at each graph theorem. The following construction separates the local calculation from the number of admissible ranks.

* [WeaveLoad](lean/Odd/WeaveLoad.lean) elaborates the proposed witness into closed functions of natural numbers. Each fine position has one owner identifier. Both tests refer to that same identifier and use the same functions to decode its label, incoming bound, slope and reserve. There is no axiom about the loader, partition or generator. An incorrect encoding still has to pass the predicates in Lean.
* The geometric check visits sorted dyadic triangles, including ties. Each leaf checks interpolation against the actual vertex table, the permutation orbit and constancy of the owner on the included fine triangles. [WeaveTree](lean/Odd/WeaveTree.lean) propagates those facts to all positions. [WeavePack](lean/Odd/WeavePack.lean) decodes comparisons of 1,296 lanes to prove that every admitted predecessor, including 36, is bounded by the stored incoming value. The local inequality uses that upper bound. The Lean proof does not need predecessor labels to be monotone.
* [WeaveRows](lean/Odd/WeaveRows.lean) checks intervals of constant owner. Every change is tested across the boundary and, when needed, through an intervening singleton. For endpoints at distance at most two this covers every possible intermediate reserve. [WeaveDiscount](lean/Odd/WeaveDiscount.lean) and [WeaveSpend](lean/Odd/WeaveSpend.lean) recover the signed inequalities in both directions. The minimum of the reserves at the two or three positions suffices because the coefficient of the reserve in the cost is nonpositive.
* [WeaveTransfer](lean/Odd/WeaveTransfer.lean) combines the two proofs. [WeaveFixed](lean/Odd/WeaveFixed.lean) and [WeaveLink](lean/Odd/WeaveLink.lean) recover the v13 prices. [WeavePrices](lean/Odd/WeavePrices.lean) checks the rates of the two new witnesses. The proofs use anchored surfaces and the previous reduction from a deficient graph to a periodic word. The pair constraints are used in the sufficient direction only.

Each witness covers all $2848^2=8111104$ fine triangles. Each of the two $t=8$ witnesses uses 80,375 sorted leaves, 1,133,662 row runs and 100 independent modules. Each $t=9$ witness uses 96,269 sorted leaves, 1,215,868 runs and 113 independent modules. Across the four, 4,893 calls to `decide +kernel` check local batches. The extra 639 batches check the slope floor for the new surface. The two-dimensional problem is checked once per witness. It is independent of the number of ranks subsequently covered.

## Charging by excess

Let $w$ be the new excess and $\delta=w-t$. For $1\le w<36$, assign a nonnegative credit $C_w$ and an integer toll $M_w$ separately. The previous formulas tied these prices to a common parameter. For an admitted edge write $A$ for the incoming label, $B_l$ for the destination label at the original position, $Y_l$ for the nonnegative reserve, and $S_l$ for the signed height difference plus 65536. The local test is
$$ A-B_l+C_w+Y_l\le \delta S_l. $$
For $\delta\ne0$, each position $h$ up to two ticks away in the direction of $\delta$, and each $v$ between $l$ and $h$, including the endpoints, require
$$
 A-B_h+C_w+Y_v-\left(M_w+\left\lfloor J/|\delta|\right\rfloor Y_v\right)
 \le \min(\delta S_l,\delta S_h).
$$
The local test also applies when $\delta=0$. Put $N=2848$, $D=NJ$, $W=3D^2+3D+1$. Require $C_w$ to dominate the underlying credit. The aggregate cost test is
$$
 (2D+1)N|\delta|(8544M_w+585888)\le 8544W C_w+\beta\delta.
$$
[VaryEdge](lean/Odd/VaryEdge.lean) and [VaryLine](lean/Odd/VaryLine.lean) use the stronger local test even at the first positions of each row. The row has at least $NJ$ terms, so its minimum reserve pays for all $N|\delta|$ endpoint comparisons. [VaryClaim](lean/Odd/VaryClaim.lean) sums the rows and cancels the potential around a period. For $w\ge36$ the earlier bound using the slope floor and label budget applies. [VaryTest](lean/Odd/VaryTest.lean) and [VaryPlans](lean/Odd/VaryPlans.lean) give the finite test and all scalar obligations. The displacement and divisibility gates are checked in Lean.

| $t$ | $J$ | Offset | First rank | Binding pair | Nonzero reserve entries |
|---|---:|---:|---:|---:|---:|
| 8 | 40 | 202 | 14061 | (2,3) | 778 |
| 9 | 260 | 859 | 103276 | (2,4) | 1046 |

The proposed costs were obtained by searching difference constraints and using linear and mixed-integer optimization on violated paths. The files [vary8.txt](lean/tools/odd/weave/vary8.txt) and [vary9.txt](lean/tools/odd/weave/vary9.txt) contain $t,J$, the number of nonzero reserves, 35 pairs of prices and the sparse triples (owner, excess, reserve). The deterministic reconstruction starts from zero and propagates label lower bounds. No optimization software is needed for reproduction.

### Changing the height function

For $t=8$ the previous heights suffice. For $t=9$ an initial witness with separate prices reached $J=274$. Allowing changes to the heights as well gave the smaller witness used in this checkpoint. [The sparse changes](lean/tools/odd/weave/moves9.txt) specify 1,642 vertices with strictly ordered coordinates. The changes range from -124 to 362 in the integer height units. [deform.py](lean/tools/odd/weave/deform.py) extends each change by the sign of the coordinate permutation. The search held all vertices incident to a larger triangle fixed.

The revised [Lean vertex table](lean/Odd/WeaveVertex9.lean) has an independent anchor proof. The geometric leaf checks use its actual values and compare the slopes over every included fine triangle. [WeaveLower](lean/Odd/WeaveLower.lean) and [WeaveHeights](lean/Odd/WeaveHeights.lean) prove an extra bound, $33423\le S$, using one comparison per row run. The proof extends the bounds to the entire periodic plane using the reflection identity, including the seam. It then constructs a new `Joint.Sheet` from the checked data. This avoids assuming the old slope facts after changing vertices.

## Limits of both height functions

[VaryFloor](lean/Odd/VaryFloor.lean) proves a restriction independent of the two chosen price lists. It applies to **all** tariffs, including signed tolls, on the **original** $t=9$ height function `Link.base9.P`, with arbitrary compatible labels, reserves and admissibility parameters. It concerns the displayed proof method only.

Set $C=C_1+C_{13}+C_{14}$ and $L=2M_1+M_{13}+M_{14}$. Assume $J\le190$. Combining the three aggregate tests with multipliers $5,5,4$ eliminates $\beta$. The area estimate gives
$$10 L + 2720\le713 C.$$
At positions $(j,l)=(28,3660),(1830,1978),(989,56)$ the admissible excess transitions $13\to1$, $1\to14$, $14\to13$ sum to give $C\le640$. At $(37,3670),(975,74),(1835,1950)$ the local transfers imply $C+Y\le674$ for the sum $Y$ of the three reserves. Use the zero-distance comparison at $(37,3670)$ twice, the local tests at the other two cells, and the directed changes $73\to74$ in row 975 and $1950\to1951$ in row 1835. This gives
$$45780+2C\le L+45Y,\qquad15450+47C\le L.$$
Together these require $157220\le243C$, contradicting $C\le640$. Each transfer is admitted already by the infinite-rank term. This argument works without any search restriction on the labels or the signs of the tolls. Thus $J\ge191$. Combining this with [Prism.rank_obstruction](lean/Odd/PrismObstacle.lean) yields **rank at least 75,786** for any safe plan with these heights satisfying these conditions. This is a lower bound, with no assertion of attainability.

### A second bound after changing the heights

The first calculation does not apply directly to the new heights. [WeaveBound](lean/Odd/WeaveBound.lean) repeats the argument with a different configuration. The credit ceiling $C\le640$ still holds. Under $J\le182$ the weighted cost estimate becomes $10L+2720\le683C$. At $(96,2862),(1320,192),(1431,2640)$, let $Y$ now sum the local reserves for $1,14,13$, respectively. The local tests give $C+Y\le770$. The directed changes $191\to192$ in row 1320 and $2640\to2641$ in row 1431 give $47884+2C\le L+43Y$. This implies $14774+45C\le L$ and hence $150460\le233C$, contradicting the credit ceiling. Thus $J\ge183$. The three slopes used to bound the admissibility parameter for $(15,2)$ remain unchanged, as checked in Lean. Combining them with this new calculation gives [Weave.price_floor](lean/Odd/WeaveCovered.lean), which excludes any starting rank below **72,781** with these specific new heights, even for different admissibility and pricing parameters. This obstruction still leaves open whether an intermediate reach or a third surface could succeed.

### Multiplier eight

[WeaveEight](lean/Odd/WeaveEight.lean) proves an analogous limit for $t=8$. At $(89,1040),(520,4476),(2238,178)$ the slopes including 65536 are $64232,53504,78872$. The three excess transitions $15\to1$, $1\to6$, $6\to15$ would sum to an allowance of $-4528$ even before charging credits. The last two are necessarily admitted. Excluding the first requires $\operatorname{joint}(15,1)<3573$. The corresponding safety condition implies
$$34849\,\mathrm{offset}+128160 J<936\,\mathrm{rank}.$$
Together with $J\ge36$ and $\mathrm{offset}\ge190$ this forces a starting rank of **at least 12,004**. This applies to the specific height function used for the two $t=8$ certificates.

### Remaining obstacles

The bounds explain why varying the prices alone cannot fill the table. Several search runs at smaller reaches did not produce a verified replacement. A timeout or a failure of a local optimization problem cannot establish a graph counterexample. The missing ranks require a further argument or more actual certificates. The individual C11 checks also require further computation to transfer their data to the kernel.

The 64 extra rows for ranks 161 through 192 used 9,982,774,112 transfer checks at $t=8$ and 12,440,258,432 at $t=9$. With $T=3rt$, $U=39$ and $R=T-t+U$, the dense C11 layout alone takes $4T^2+U(R+1)(R+2)/2$ bytes. At the upper end of each gap this would be 2.68 TB for $t=8$ and 182.72 TB for $t=9$ in decimal units, before scratch space. The current code explicitly restricts the supported dimensions. These are estimates of the dense layout, not lower bounds for decision procedures. No sweep of the full gap was attempted.

## Reproduction

The v14 entry point is a separate Lake target so the original default build still works without generated data. Use the pinned Lean toolchain, Mathlib cache, Python 3.10+ and a C++17 compiler. Run from `lean/`. On a new checkout first run `lake exe cache get`. The main commands are

~~~sh
bash tools/odd/build-v14.sh
bash tools/odd/audit-v14.sh
bash tools/odd/replay-v14.sh
~~~

The build script runs `python3 tools/odd/weave/prepare.py`, `python3 tools/odd/weave/parts.py`, `lake build` and `lake build OddWeave` with `LEAN_NUM_THREADS=1`. The preparation step creates four untracked inputs under `.lake/weave/`, about 510 MiB total. Use it before building the named target. It uses the compressed R12 witnesses in [out/odd-v13](out/odd-v13), the new sparse prices, reserves and height changes, and the earlier Joint tables. It checks the expected [SHA-256 of each input](out/odd-v14/stage.txt). `prepare.py --check` regenerates them and checks the cache. `parts.py` compares all generated part statements. Use `parts.py --write` to regenerate these statements. For a local modification of data, recompile the corresponding data module and its dependents. Lake does not track the binary file read by the elaborator.

For bounded parallelism, one can run the following first. This builds and replays the data blocks using two workers and stops at any failure. Continue with the build and audit above, then use `bash tools/odd/replay-v14.sh --small` for the remaining modules. Do not launch the two strategies concurrently.

~~~sh
LEAN_NUM_THREADS=1 lake env python3 tools/odd/weave/stages.py --jobs 2 --replay
~~~

The [timings](out/odd-v14/timings.csv) give the elapsed build and replay times for all 426 part modules, including waiting for CPU. The jobs on the four-core, 16 GiB cloud worker overlapped. The median time per block was 73.10 seconds to build and 75.22 seconds to replay. The UTC clock columns cross midnight during the last group. Budget hours for the data checks and additional disk space for the Lean cache and ephemeral files. The counts in the Lake logs include reused historical dependencies. This run used the incremental default and named builds, [axiom reports](out/odd-v14/audit.txt), [new module replays](out/odd-v14/replay.txt) and the [checked Lean examples](lean/OddWeaveTests.lean). The audit checked 78 transitive axiom reports and 51 examples. All 467 new library modules passed replay from their imports. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

### Independent checks and lookup

~~~sh
python3 tools/odd/weave/parameters.py
python3 tools/odd/weave/prepare.py --check
python3 tools/odd/weave/reproduce.py --check
python3 tools/odd/weave/reject.py
python3 tools/odd/weave/query.py --check
node tools/odd/weave/check_ui.mjs
python3 tools/odd/weave/query.py 192 9
python3 tools/odd/weave/query.py 193 9
python3 tools/odd/weave/query.py 103276 9
python3 tools/odd/weave/query.py 10 --d 290
~~~

The standalone [C++ verifier](lean/tools/odd/weave/verify.cpp) checks all fine triangles, both endpoints and every relevant intermediate position. It uses monotonicity of the labels only after checking it. The [external log](out/odd-v14/external.txt) includes the independent reconstruction of the new interval certificates and C11 probes. The [negative controls](out/odd-v14/negative-controls.txt) remove all reserves, then insert large false reserves on the zero-displacement lane. Lean tests also reject deliberately broken owner data and run headers.

The [individual manifest](out/odd-v14/certificates.csv) keeps all 670 records, including the 28 already proved by the kernel. Use `--new` with the reproduction script for both interval checks and all 64 added individual cases, `--block 9 161 192` for one block, `--row 192 9` for one pair, or `--all` to include the earlier C11 runs. Each added individual result was checked during generation. The full historical C11 search was not repeated.

[Open the local reader](out/odd-v14/consulta.html) or use the Python commands. Node 18+ can cross-check the HTML against the [CSV](out/odd-v14/intervals.csv) at all 6,906,875 positions. Each bit plane has 863,360 bytes. Read `known.bits` before interpreting `positive.bits`. The `kernel.bits` plane identifies unconditional Lean results in the v10 set. The Python reader verifies the [manifest](out/odd-v14/catalog.json), ordering and padding. The serialization is checked by software. The mathematical basis of the three statuses and their cardinalities is proved separately in Lean.

## Prior work

See [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) on repeatable layers and finite search. [Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) proved the $r=2$ case. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) discusses a separate build and bridge. No claim about acceptance of the PR is made here. [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) gives prior negative results for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, restricted here to admissible degrees. See the [v13 report](PART-II-V13.md) for the earlier contributions and proof chain.
