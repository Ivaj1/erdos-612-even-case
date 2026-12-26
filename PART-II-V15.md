# Erdős 612(ii) · v15

This work extends [v14](PART-II-V14.md) at `954a4ded684ea31f9da40051e0e3bc896e5b4acd`. It proves two larger intervals and identifies limitations of two approaches to the remaining ranks. The explicit classification is incomplete. Part (i), the v14 witnesses and the previous proof modules are unchanged. No independent review of v15 is claimed.

## Result

For the [original question on pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), fix integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$. Write $B(r,t)$ for the existence of a real constant $C$ such that every simple finite connected $K_{2r+1}$-free graph $G$ of **minimum degree exactly $d$** satisfies
$$
 \operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C.
$$
The coefficient of the order equals $1/(rt)$. [Rim.original](lean/OddRim.lean) states the graph inequality itself. `Rim.asymptotic` covers sufficiently large orders. The constant is quantified before the graph. The unchanged `Scalar.width_iff` supplies the exact reduction to cyclic words. Only the necessary pair inequalities and positivity of the widths are used to prove the two new positive intervals.

* [Rim.interval8](lean/Odd/RimCovered.lean) proves $B(r,8)$ for $r\ge11433$, adding 2,628 positions.
* [Rim.interval9](lean/Odd/RimCovered.lean) proves $B(r,9)$ for $r\ge99981$, adding 3,295 positions.
* [Rim.complete_tail](lean/OddRim.lean) gives **$B(r,t)\iff t\le9$ for every $r\ge99981$ and $t\ge1$**.

For all admissible pairs the following rule remains necessary. Its sufficiency is kernel-checked outside `Rim.waiting`.

~~~text
r = 2  or  t ≤ 9  or  (t = 10 and (r ≤ 9 or r = 12))
or (t = 11 and r ≤ 15) or (r ≤ 7 and t ≤ 13) or (r ≤ 6 and t ≤ 14)
or (r ≤ 4 and t ≤ 16) or (r ≤ 3 and t ≤ 21).
~~~

In particular, ranks 10, 11, 13, 14 and 15 give a negative answer at $t=10$ and a positive one at $t=11$. No monotonicity is assumed. The earlier decision theorem still applies at each fixed pair.

## Inventory on the 6,906,875 positions of v10

| $t$ | Original ranks | Kernel | External C11 only | Unknown | Unknown ranks |
|---|---|---:|---:|---:|---|
| 6 | 19–80 | 13 | 49 | 0 | none |
| 7 | 19–278 | 5 | 255 | 0 | none |
| 8 | 19–462871 | 451444 | 169 | 11240 | 193–11432 |
| 9 | 19–6443718 | 6343743 | 169 | 99788 | 193–99980 |
| **Total** | | **6795205** | **642** | **111028** | |

All 6,795,847 evaluated positions in this set are positive. The [formal inventory](lean/Odd/RimInventory.lean) proves both outstanding counts, 111,670 without unconditional kernel proofs and 111,028 without evaluations. The 642 individual rows verified externally cover 32–80 for $t=6$, 24–278 for $t=7$ and 24–192 for each of $t=8,9$. The [Lean reader](lean/Odd/RimQuery.lean) separates the evidence levels. `Rim.external_answer` requires an actual `Catalog.Valid` witness. The C11 manifest was preserved byte for byte. It lists 88,873,047,928 checks for those 642 rows. The raw payloads for the existing loader, excluding headers, would sum to 129,206,372,760 bytes if all materialized. The largest would take 637,923,504 bytes before packing, temporaries and the Lean environment. This explains why I did not attempt a wholesale import of the individual data here. The figures describe the present representation.

See the [offline reader](out/odd-v15/consulta.html), [ranges](out/odd-v15/intervals.csv) and [manifest](out/odd-v15/catalog.json). The three bit planes have 863,360 bytes each. Always test `known` before reading `positive`. The Lean classification is independent of the serialization. [compare.py](lean/tools/odd/rim/compare.py) checks that the exact set of changed bits in each plane consists of the two new intervals.

## Letting the translated point leave the triangle

In v14 the displacement was chosen to ensure that every intermediate point stayed on the triangular chart. This is stronger than what the coupled sums require. The periodic height exists on the whole plane, and it is possible to extend the correction through the boundary. The new argument changes the definition of the potential and the inequality used at a crossing.

Use $N=2848$, $D=NJ$ and $m=9tr+3H$ with reach $J$ and offset $H$. Take the same average over $|a|,|b|,|g|\le D$ with $a+b+g=0$. Write $X(c,a)=8544c+2848H+3a$. For positive widths $c,e,f$ with $c+e+f=t(3r-1)+w$, put
$$
 x=X(c,a),\qquad y=X(e,b),\qquad z=X(f,g)-8544(w-t).
$$
Then $x+y+z=Nm$. [RimShift](lean/Odd/RimShift.lean) requires $H\ge3J$, $H\equiv1\bmod3$ and $m>3(2D+1)$ in addition to the chart and pair tests. Thus $x,y,X(f,g)>0$ and $z\ne0$, but $z$ can be negative.

[RimPad](lean/Odd/RimPad.lean) uses the old correction at $(x,y)$ when $y\ge0$ and $x+y<Nm$, and the constant $Q$ elsewhere. The extra reserve is set to zero at negative second indices. The rotation identity continues to hold for the height. For $w\ge36$, the global slope floor 33423 and the bound on $Q$ suffice as before.

For $w<36$, put $\delta=w-t$ and use $C_w,M_w$ for the v14 credit and toll. In a paired comparison the other translated third coordinate is $W=X(f,g')>0$. The starting and ending face indices differ by at most two. The new proof also retains the physical separation $W-z<m$, obtained from the actual row length. [RimBorder](lean/Odd/RimBorder.lean) distinguishes four possibilities.

1. If $z>0$ and $y+W<Nm$, both endpoints use the v14 certificate.
2. If $z<0$, the local comparison uses $Q$ on both sides, with zero extra reserve. If also $y+W\ge Nm$, both paired labels equal $Q$.
3. On reentry, $z<0$ and $y+W<Nm$. The first index lies in $[-2,-1]$ and the second lies in $[0,1]$. A lower bound $L$ for just these four slopes in each strip, and nonnegativity of the target correction, suffice.
4. On exit, $z>0$ and $y+W\ge Nm$. Now $0<x\le W-z<m$, so the source correction is in row zero. It suffices to bound that row by $A$.

Either exterior event implies $3t+3+H\le3w+3J$ by positivity of the actual widths, applied to the appropriate translation. For such $w$ the scalar checks require $\delta>0$, $M_w\ge0$, $\lfloor J/\delta\rfloor\ge1$ and
$$
 C_w\le33423\delta,\qquad A-Q+C_w-M_w\le33423\delta,\qquad
 Q+C_w-M_w\le L\delta.
$$
The coefficient of the intermediate reserve is nonpositive. [RimLine](lean/Odd/RimLine.lean) combines these estimates with the same minimum-reserve trick and coupled row sum used in v14. [RimClaim](lean/Odd/RimClaim.lean) sums over the hexagon and cancels the resulting potential around the period. In the graph proof the positive-width premise comes from `Word.live`.

| $t$ | $J$ | $H$ | $Q$ | $A$ | Certified $L$ | Smallest crossing $\delta$ |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 40 | 145 | 356000 | 711488 | 34900 | 10 |
| 9 | 260 | 808 | 411500 | 792954 | 36150 | 11 |

[RimCheck](lean/Odd/RimCheck.lean) uses packed comparisons for all 5,695 positions of row zero, including a proof for the capped predecessor, and four slope tests for each of 2,848 strips. [RimData8](lean/Odd/RimData8.lean) and [RimData9](lean/Odd/RimData9.lean) evaluate the actual inputs by kernel reduction. `Weave.covered8` and `Weave.covered9` supply the full interior checks without changes. Their predicates use the same mask and reach and are independent of the new rank and offset.

## Where the argument stops

**Fixed data.** [RimOptimal](lean/Odd/RimOptimal.lean) proves that the resulting starting ranks are the best possible for these masks, prices, surfaces and labels under the stated rim tests, allowing changes to the reach, offset, constant, declared bounds and bias. Adding the two paid inequalities at $w=t-1,t+1$ eliminates the bias and forces $J\ge40,260$ respectively. The actual maximum labels occur at indices 4278 and 4798 with predecessor 1. The minimum slopes 34936 and 36182 occur at $(0,0)$ and $(624,0)$. A smaller offset would require the following incompatible inequalities.

| $t$ | $\delta$ | Lower bound on $Q$ | Upper bound on $Q$ | Forced offset | Binding pair | First excluded multiple |
|---|---:|---:|---:|---:|---|---:|
| 8 | 9 | 388751 | 336354 | 145 | (2,3) | 1427 |
| 9 | 10 | 444361 | 376183 | 808 | (2,4) | 1690 |

**Changing prices and labels.** [RimLimit](lean/Odd/RimLimit.lean) adapts the v14 forbidden triples to the weaker safety requirement. The three transfers alone imply the same cap restrictions on $(15,1)$ and $(15,2)$ respectively. The new gates give $34849H+128160J<936r$ at $t=8$ and $29408H+128160J<576r$ at $t=9$. With $H\ge3J+1$, the paid condition $J\ge36$ and the v14 bound `Vary.Shift.reach_floor` of 183 for the modified nine surface, the starting ranks must still be at least **8,988 and 68,799**, respectively. These are lower bounds for this sufficient criterion. Their attainability is unknown.

**Tying corrections at vertices.** A different way of avoiding a crossing loss would be to use one common limiting correction $G(i,j,u)$ from all incident faces. [RimCorner](lean/Odd/RimCorner.lean) rules out the precise test `Common` for these surfaces, even with an arbitrary common real scale $K$ and zero extra costs. At $i+j+k=N$ with $3t(iw+ju)<2Nuw$ it would require
$$
 G(i,j,u)-G(j,k,w)\le (w-t)(K+\operatorname{slope}_P(F))
$$
for every face $F$ incident at $(j,k)$. The three strict tests below have total excess $3t$, so both $G$ and $K$ cancel after rotation. Each ordered pair of face indices is in the chart of the target.

| $t$ | Vertex | Excess triple | Three face indices | Sum of right sides |
|---|---|---|---|---:|
| 8 | (904,88,1856) | (10,1,13) | (88,3712), (1855,1808), (904,175) | −31528 |
| 9 | (812,72,1964) | (11,1,15) | (71,3928), (1963,1624), (812,142) | −24560 |

These obstructions do not give counterexamples to the graph inequality. A change of heights, or a proof that keeps track of which face changes can occur together, is outside their scope. A concrete next test is to impose the three zero-sum constraints above on a new height search before optimizing any transfer prices. Another option is to condition the paired endpoint estimates on the actual two exterior widths from `Scalar.Word.rule`. Neither proposal supplies a proof for an unknown position.

## Reproduction

Use the pinned Lean toolchain, Mathlib cache, Python 3.10+ and a C++17 compiler. Run from `lean/`. On a fresh checkout run `lake exe cache get` first. The build prepares the four inherited inputs in `.lake/weave` if needed, checks their digests and builds both targets. A fresh build includes the large v14 dependencies.

~~~sh
bash tools/odd/build-v15.sh
bash tools/odd/audit-v15.sh
bash tools/odd/replay-v15.sh
python3 tools/odd/rim/diagnose.py
python3 tools/odd/rim/compare.py
python3 tools/odd/rim/query.py --check
python3 tools/odd/rim/query.py 99981 --d 2699478
python3 tools/odd/rim/query.py 99980 9
node tools/odd/rim/check_ui.mjs
~~~

The two sample queries return a kernel proof and an unknown answer. Node 18+ is needed only for the offline reader test. `query.py --write` regenerates the three bit planes, interval CSV and JSON. For individual external rows see the existing `tools/odd/weave/reproduce.py --block T LOW HIGH`. The diagnostics use integer arithmetic and have no role in the proof.

The [incremental build](out/odd-v15/build.txt) completed 20,363 and 21,298 jobs with existing dependencies cached. The log retains the commands, digests, new build messages and totals. Historical warnings are omitted. The [audit](out/odd-v15/audit.txt) checks 51 transitive axiom reports against `propext`, `Classical.choice` and `Quot.sound`. It includes 50 examples, with negative controls for both rank tests, offsets and label bounds. [Leanchecker](out/odd-v15/replay.txt) successfully replayed all 16 new library modules. The [integer and interface checks](out/odd-v15/external.txt) include both sides of each boundary. The JavaScript function was compared with every CSV position. No full clean build of past versions, second run of the C11 search or independent review was performed for this checkpoint.

## Prior work

The background and citations in [v14](PART-II-V14.md) still apply. See [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite search, [Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) for $r=2$ and [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) for prior negative results at large degrees. No priority claim is intended.
