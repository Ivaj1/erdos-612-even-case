# Erdős #612(ii) with fixed minimum degree

This report extends [v4](PART-II-V4.md) and supersedes its inventory. The previous Lean proofs and tables are unchanged. Astra Max generated the results and the [cycle appendix](PART-II-CYCLES.md). No human review, external acceptance or priority is claimed.

## The statement

In the [1989 paper by Erdős, Pach, Pollack and Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), fix integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$. Write $P(r,t)$ for the assertion in part (ii) that all finite, connected $K_{2r+1}$-free simple graphs of minimum degree **equal to** $d$ satisfy

$$D\le \frac{3r-1}{rd}n+O_{r,d}(1)=\frac{n}{rt}+O_{r,d}(1).$$

Here $n$ is the order and $D$ is the diameter. The constant can depend on the fixed parameters. [OddProgress](lean/OddProgress.lean) includes `Progress.resolve_original` and `resolve_eventual` for the all-orders and sufficiently-large-orders versions. By `resolve_sharp`, whenever the claim is true the stronger inequality $rt(D+1)\le n$ holds. Part (i) has not been changed.

## Explicit results

The following list gives the **only possible true cases**, by [the formula](lean/Odd/ExplicitRule.lean) and `Progress.necessary_rule`. It is also sufficient outside five explicit intervals, by `Progress.explicit_iff`. The degree and asymptotic versions are `Progress.explicit_original` and `Progress.explicit_eventual`.

| Rank | Multipliers satisfying the formula | Remaining uncertainty |
|---|---|---|
| 2 | all | none |
| 3 | 1–21 | none |
| 4 | 1–16 | none |
| 5–6 | 1–14 | none |
| 7 | 1–13 | none |
| 8–9, 12 | 1–11 | none |
| 10–11, 13–15 | 1–9 and 11 | none |
| 16 | 1–9 | none |
| 17 and above | 1–9 | only the intervals below |

In particular, for every $r\ge13$ and $t\ge10$ the answer is **true exactly at $(13,11),(14,11),(15,11)$**. These three rows exhibit the same failure at 10 and recovery at 11 as rows 10 and 11. For every $r\ge12\,633\,107$ the answer is **true exactly when $t\le9$**, or equivalently $d\le9(3r-1)$ among admissible degrees.

| $t$ | Ranks still unevaluated, inclusive | Count |
|---|---|---:|
| 5 | 17–127 | 111 |
| 6 | 17–139 | 123 |
| 7 | 17–756 | 740 |
| 8 | 17–948,167 | 948,151 |
| 9 | 17–12,633,106 | 12,633,090 |
| All | | 13,582,215 |

The previous count was 39,278,801. The reduction is 25,696,586 pairs. Both counts are verified in Lean by `Progress.solved_count` and `Progress.pending_count`. Neither a monotonicity assertion nor a prediction for the remaining inputs is used in the proof. The precise equivalence `Progress.remaining_iff` says that this formula would be the full answer if and only if all the listed inputs were positive. Any counterexample among them would require a further exception.

* [CSV grouped by rank](lean/tools/odd/progress.csv)
* [Offline calculator in Spanish](lean/tools/odd/explorar-v5.html)
* `Progress.verdict` gives an optional answer from the completed proofs. A missing answer means an unevaluated pair. `Progress.resolve` invokes the exact finite algorithm only on those pairs.

## The 77 remaining cases with large multipliers in v4

The [period data](lean/tools/odd/ribbons.txt) give 74 negative certificates with 31,778 layers in total. Each record has $r,t$, period length, then entries $a+4096u$ encoding size and cap. In local order the colour sizes are $\min(u,(a-ju)_+)$ for $0\le j<2r$. Reverse the order on odd layers. There are 4,173 adjacent pairs sharing at least one colour. For each occupied colour, subtract that colour's multiplicity in all three layers when counting neighbours.

[Odd.Ribbon](lean/Odd/Ribbon.lean) checks the packed integers, the periodic adjacency conditions, a vertex attaining degree exactly $d$ and the strict total-mass inequality. The older `colored` construction turns each witness into arbitrarily large connected counterexamples. [Odd.Upper](lean/Odd/Upper.lean) combines the witnesses with three positive tables verified by [Odd.Larger](lean/Odd/Larger.lean). The corresponding row proofs use kernel reduction. [Odd.DirectCheck](lean/Odd/DirectCheck.lean) and [Odd.FourLoad](lean/Odd/FourLoad.lean) allow seven-bit clique counts for the 24 direct cases of $t=4$ and the five remaining cases at $r=16$.

## An exact criterion using only two integers per layer

The unrestricted criterion in this version uses a finite alphabet of size $(2d+1)(d+1)$. Its equivalence to the graph statement includes necessity. In particular, using colours on the construction side does not assume that the original graph is colourable with $2r$ colours.

### From a graph to a word

Set $k=2r$. Take three consecutive distance layers of sizes $a,b,c$, with excesses $p,u,w$, where $u$ is the total size of the three layers centred on $b$ less $d$. Missing neighbours include the vertex itself. A vertex of the middle layer misses at most $u$ vertices among the three layers. The corresponding bounds for the other layers are $p,w$.

Take a maximal clique of size $m$ in the middle layer. Extend this same clique independently into each neighbour. A maximal clique covers its layer by the sets of vertices missed by its members. Each extension adds at most $k-m$ vertices. Summing the three missing-neighbour counts for the original clique proves simultaneously

$$b\le mu,\quad b+a\le mu+(k-m)p,\quad b+c\le mu+(k-m)w,$$
$$b+a+c\le mu+(k-m)(p+w).$$

See [Palette.pivot](lean/Odd/PaletteLocal.lean). Each layer fills consecutive colour classes of size $u$, followed by a possible remainder. Reverse the orientation at every step. For a positive class in slot $i$ in the middle layer, the corresponding slots in the neighbours are $j=k-1-i$. If the left slot is occupied too, the sum of these two class sizes is at most $\min(u,p)$. For $u\le p$, substitute $i+1\le m$ in the upper bound for $b+a$. For $p\le u$ use the other layer as pivot instead. Repeat on the right. When all three classes are occupied and $u\le p+w$, the triple inequality bounds the total by $u$ in the same way. When $u>p+w$ the two pair bounds suffice. See [Palette.share](lean/Odd/PaletteArithmetic.lean).

Therefore using local colours cannot reduce the available neighbour count below $d$. Clip each class to $d$. This preserves any lower bound of $d$ on a sum of class sizes. Since $b\le d+u$, the clipped layer has size at most $2d$ and cap at most $d$. [PaletteLetters](lean/Odd/PaletteLetters.lean) gives the clipping formula and [PaletteBFS](lean/Odd/PaletteBFS.lean) handles empty outside layers and the entire diametral decomposition.

### From a word to a graph

A letter records a size and a cap. Let $m(B)$ be its actual mass in the first $k$ slots. A legal triple $A,B,C$ has a nonempty centre, and each occupied central slot sees at least $d$ vertices in the other colours in the three layers. For any word of $l$ legal triples keep the $l$ centres. Add a two-colour layer of size $2d$ at each end, then add two more layers of sizes $d$ and 1 at one end. Consecutive layers have occupied extreme colours in opposite orientations, giving a connected path to which every vertex attaches. The initial vertex has degree exactly $d$. All other vertices have degree at least $d$. The graph uses $k$ colours, has order $\sum m(B)+5d+1$ and diameter at least $l$. The details are in [PaletteBuild](lean/Odd/PaletteBuild.lean) and [PaletteDegree](lean/Odd/PaletteDegree.lean).

By the earlier exact diameter bound, $P(r,t)$ implies $rt\,l\le\sum m(B)+5d+1$ for each such word. Maximise the deficit of a word ending at a given ordered pair of letters, allowing an empty word. This gives an integer function $0\le f\le5d+1$ satisfying

$$f(A,B)+rt\le m(B)+f(B,C)$$

for every legal triple. Conversely these inequalities telescope on the word of any graph. [Palette.exact_iff](lean/Odd/PaletteExact.lean) proves this equivalence. [PaletteTest](lean/Odd/PaletteTest.lean) proves that the last full class and the possible partial class suffice for checking a triple, and implements the decision procedure by the existing bounded relaxation.

There are at most $((2d+1)(d+1))^2$ variables and $((2d+1)(d+1))^3$ triple inequalities. This is a polynomial bound in the numerical degree. The generic Lean implementation scans pairs of states and uses a finite table. Its worst-case cost is still prohibitive at large degrees. The explicit results above do not depend on running it on the residual inputs.

## Positive ranges for multipliers 4 through 7

The interior data use the older triangular grids and new integer correction labels. See [HalfMotion](lean/Odd/HalfMotion.lean), [HalfBound](lean/Odd/HalfBound.lean), [HalfEdge](lean/Odd/HalfEdge.lean) and [HalfReach](lean/Odd/HalfReach.lean). With grid size $N$, cap limit $U$, slope floor $L$ and translation $h$, define the budget $(U-t)L$, coordinate $X(c)=N(3c+h)$ and lattice spacing $m=9tr+3h$. The position outside the triangle is assigned the smaller of the budget and $qL$, where $q=\lfloor(h+5)/3\rfloor$.

If either endpoint lies outside, positivity of the layer sizes forces the excess $w$ to satisfy $w-t\ge q$. When the source is outside this pays the charge. For a step of length at most $m$ ending outside, a source inside must have $X(c)\le m$ and nonzero remainder, hence be in row zero. It suffices for every charge in row zero to be at most $2qL$. This is automatic for the original shifts in the third column below. The shifted versions recheck that row and reuse the full interior tests by comparing the ratios of shift to rank, as proved by `Mesh.Half.restrict`.

| $t$ | $N,U$ | First shift and rank | Final shift and rank |
|---|---|---|---|
| 4 | 61, 13 | 10, 40 | 10, 40 |
| 5 | 91, 18 | 16, 157 | 13, 128 |
| 6 | 172, 24 | 22, 162 | 19, 140 |
| 7 | 193, 26 | 25, 995 | 19, 757 |

At $t=6$ the last improvement also requires handling steps longer than $m$. Their length is at most $2m$ and $w-t\ge15$. They encounter at most five consecutive triangles along the line. [HalfT6Reach](lean/Odd/HalfT6Reach.lean) checks that every incoming label is at most 15 times the minimum rise on these five triangles. Consequently the rise alone pays for the whole incoming label. [HalfT6Edge](lean/Odd/HalfT6Edge.lean) combines this with the boundary and interior checks. As before, $w\ge U$ is covered by the global slope floor.

## Why the new large ranks occur

The two adaptive grids use $N=2848$, $U=36$, denominator 65,536, lower slope $L=33423$, upper slope $H=131071$ and budget $B=(36-t)L$. Data are in [joint8.txt](lean/tools/odd/joint8.txt) and [joint9.txt](lean/tools/odd/joint9.txt). Integer checks are reflected in the kernel by [JointCore](lean/Odd/JointCore.lean) and its supporting lemmas. The C++ file reproduces the integer checks during data generation. It is outside the proof.

| $t$ | $Q$ | Reference rank $R$ | Stored leaves | Leaves after splitting ties | Final rank |
|---|---:|---:|---:|---:|---:|
| 8 | 4,100 | 1,050,000 | 75,231 | 80,375 | 948,168 |
| 9 | 37,000 | 14,000,000 | 91,157 | 96,269 | 12,633,107 |

**Joint coordinates.** For three consecutive displacements $a,b,g$ summing to zero with absolute values at most $J$, the error in a pair test is bounded by $aw+bu\le J\max(u,w)$. Taking the worst perturbation in the two coordinates separately would overestimate this error. Write $J_0=Q+36$, $h_0=3(J_0+36)+1$. For $(b,z,v)=(uw,u+w,\max(u,w))$, and for $(w,1,1)$ in the single-coordinate test, the mask stores the larger of the two floors

$$\left\lfloor\frac{5696b}{3t}\right\rfloor,\qquad
\left\lfloor\frac{17088Rb+2848h_0z+8544J_0v}{9tR+3h_0}\right\rfloor.$$

For the translated coordinates $8544c+2848h+8544a$ at rank $r$, the corresponding pair expression is a multiple of $g_0=\gcd(u,w)$. The single test has $g_0=1$. If the stored value is $M$, [JointShift](lean/Odd/JointShift.lean) compares the first excluded multiple, requiring

$$17088rb+2848hz+8544Jv < (9tr+3h)g_0(\lfloor M/g_0\rfloor+1).$$

The slope at infinity and the comparison at the starting rank suffice. This keeps all local and boundary conditions in force without repeating the table over a range of ranks.

**Boundary losses.** Put $\delta=|w-t|$, $A_w=B+H(t-w)_+-L(w-t)_+$ and $C_w=\lceil A_w\delta/Q\rceil$. On a triangle the table gives the transfer inequality with credit $C_w$. When crossing a line with $w<t$, the source test gives $G_{\rm in}+\delta S_1+C_w\le B$. The target test with incoming cap 36 gives $G_{\rm out}\ge\delta S_2+C_w$. For an intermediate third slope, both families of lines have been crossed. [JointStep](lean/Odd/JointStep.lean) bounds the loss per line by

$$D_w=B-L\max(1,w-t)-2C_w\,\mathbf{1}_{w+1=t}$$

for nonstationary steps with $w<36$. For $w=t$ the segment stays in one cell. For $w\ge36$ the lower slope alone suffices.

**Averaging.** Each of the three projections runs through consecutive integers from $-J$ to $J$. Each family of grid lines contributes at most $\delta$ crossings over the translates. The required inequality, allowing a total adjustment $\beta$ to the telescoping scale, is

$$2\delta(D_w+C_w)\le(2J+1)C_w+\beta(w-t).$$

| $t$ | $J$ | $h$ | $\beta$ | Active excesses | Active mask pairs |
|---|---:|---:|---:|---|---|
| 8 | 3,745 | 11,329 | 150,800 | 7, 10 | (19,2), (29,8) |
| 9 | 33,425 | 100,354 | 133,850 | 8, 15 | (29,2) |

[JointLimits](lean/Odd/JointLimits.lean) proves that the indicated excesses already force these lower bounds on $J$ for **any integer** $\beta$. At 8 the two displayed mask pairs force $r\ge948168$ when $h\equiv1\pmod3$. At 9 the indicated pair and $h>3(J+26)$ force $r\ge12633107$. Both ranks are attained by the certificates. These are lower bounds for the specified system of inequalities. They give no negative instances for the graph conjecture. Further substantial gains would need to change an ingredient such as the masks, the crossing-loss estimates or the choice of potential.

## Provenance and scope

[Earlier reports](PART-II.md) and the [proof notes](lean/ODD-PROOF.md) document the prior formalisation. [Cambie and Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) discuss repeatable layers and finite search. [Kenta Kitamura, commit 66060d98](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) proved the $K_5$ estimate and gave a $K_7$ counterexample. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports a separate build and bridge, with no inference here about PR acceptance. [Hangdi Chen and Yaojun Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) give counterexamples for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, restricted here to admissible degrees. No claim of bibliographic priority is intended.

## Reproduction

Use the pinned Lean 4.37.1 toolchain and mathlib manifest. The source archive contains all certificates. If using the compressed patch instead, apply it at the repository root on the v4 commit with `gzip -dc erdos-612-ii-v5.patch.gz | git apply --index -`. Start the following commands from the root of the resulting tree.

```bash
cd lean
lake exe cache get
bash tools/odd/build-v5.sh
bash tools/odd/audit-v5.sh --node
bash tools/odd/replay-v5.sh
```

The build script stages the large proof modules separately for machines with limited memory and finishes with the default `lake build`. If v4 is already built, `bash tools/odd/build-v5.sh --from-v4` skips its staging. For a direct incremental build use `LEAN_NUM_THREADS=1 lake build`. A full build or kernel replay can take hours. The dependency cache, local build products and Lean toolchain are excluded from the archive.

The audit uses Python 3.10 or later with assertions enabled and a C++17 compiler (default `g++`). Omit `--node` to skip testing the HTML logic with Node.js. The script regenerates the Lean data from the inputs and compares them with the committed sources. See [audit-v5.sh](lean/tools/odd/audit-v5.sh) for the generator commands. Running the individual generators without `--check` writes the data files. The search that found the inputs is unnecessary for verification. The Lean kernel checks the certificates.

Run these commands from `lean/` for the theorem statements, a positive exception, a rank with open cases, the last open input, the next closed input and a coloured counterexample.

```bash
lake env lean OddProgressTests.lean
lake env lean --run ExportProgress.lean 13 11
lake env lean --run ExportProgress.lean 17
lake env lean --run ExportProgress.lean 12633106 9
lake env lean --run ExportProgress.lean 12633107 9
python3 tools/odd/progress.py --show 13 10
```

With two arguments the Lean program prints `true`, `false` or `unevaluated` for a valid pair. With one argument it lists the unresolved multipliers. With no arguments it exports the ranks 13 through 1,024 and the two sides of the two larger cutoffs. The Python command emits a verification message followed by a JSON object. For $(13,10)$ the period of 378 layers contains 49,138 vertices, two short of $13\cdot10\cdot378$.

## Recorded checks

Astra Medium matched the source archive to the v4-to-v5 patch, compared the CSV and HTML against the standalone files, and ran `python3 tools/odd/progress.py --node`. The records below are Astra Max’s checks before integration with the public asymptotic bridge.

* The [default build](out/odd-v5/build.txt) finished 19,561 jobs on the cloud workspace using cached dependencies. The transcript counts 20,935,646 repeated import diagnostics from legacy module syntax. This run used the staged build products. It was not a second build from an empty cache.
* The [inspection](out/odd-v5/inspection.txt) covers the actual graph predicates, the exact criterion, the explicit formula and both directions of the residual reduction. All 79 axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The test file includes 55 checked examples.
* The [data audit](out/odd-v5/audit.txt) checked the new certificate inputs, the 1,016 rows exported by Lean and 431,340 calculator queries plus three larger inputs. The [example log](out/odd-v5/entry-points.txt) includes positive, negative and unevaluated pairs.
* The [replay log](out/odd-v5/replay.txt) collects successful `leanchecker --verbose` runs for all 166 new theorem modules, in separate batches under the Lake environment. The reproduction script covers the same set.

The inventory counts inputs awaiting explicit evaluation in this development. No independent review of this checkpoint or resolution of those five intervals is claimed.
