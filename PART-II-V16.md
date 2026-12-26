# Erdős 612(ii) · v16

This checkpoint starts at [v15](PART-II-V15.md), commit `d930537c517636280e53497d3696d6226d0ae005`. It changes the exact local reduction, proves a fixed-rank bound for arbitrarily long passages, and identifies a failure of a proposed interval certificate. **The explicit classification is incomplete. No new pair has been assigned a truth value.** The part (i) sources and the earlier proofs and tables are unchanged. No independent review of v16 is claimed.

## Statement and evidence

As in the [original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), take integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$. Write $B(r,t)$ for the existence of a constant $C\in\mathbb R$ such that every finite simple connected $K_{2r+1}$-free graph $G$ of **minimum degree exactly $d$** satisfies

$$\operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C.$$

The constant can depend on the pair. [Port.original](lean/OddPort.lean) states the inequality and proves an equivalence with a finite system of integer inequalities for all the remaining unknowns. `Port.asymptotic` includes the eventual-order formulation. This is a decision criterion. [Rim.complete_tail](lean/OddRim.lean) remains the explicit classification $B(r,t)\iff t\le9$ for all $r\ge99981$. The full rule including the small-rank exceptions and the exact boundary of its proof are in [v15](PART-II-V15.md).

| $t$ | v10 ranks | Kernel | Only external C11 | Unknown | Unknown ranks |
|---|---|---:|---:|---:|---|
| 6 | 19–80 | 13 | 49 | 0 | none |
| 7 | 19–278 | 5 | 255 | 0 | none |
| 8 | 19–462871 | 451444 | 169 | 11240 | 193–11432 |
| 9 | 19–6443718 | 6343743 | 169 | 99788 | 193–99980 |
| **Total** | | **6795205** | **642** | **111028** | |

The 642 positive rows verified only by external integer checks are $r=32$–$80$ for $t=6$, $24$–$278$ for $t=7$, and $24$–$192$ for each of $t=8,9$. This leaves 111,670 positions without unconditional kernel evidence. See the [unchanged reader](out/odd-v15/consulta.html), [ranges](out/odd-v15/intervals.csv), [manifest](out/odd-v15/catalog.json) and [Lean lookup](lean/Odd/RimQuery.lean). The v16 audit checked the bit planes and boundary queries. It did not rerun the previous 642 certificate calculations.

## A smaller exact graph

The starting point is [Scalar.width_iff](lean/Odd/ScalarWord.lean). A refutation is equivalent to a periodic word of positive widths $a_i\le2d$ with $u_i=a_{i-1}+a_i+a_{i+1}-d>0$, all the exact pivot constraints, and mass less than $rtn$ over the period $n$. At three consecutive widths $(x,y,z)$ with excesses $(p,q,w)$, let $m(y,q)=\lceil y/q\rceil$. The [contact condition](lean/Odd/Contacts.lean) at $y$ reads

$$m=m(y,q)\le2r,\qquad y+[x-(2r-m)p]_++[z-(2r-m)w]_+\le mq.$$

Here $[b]_+=\max(b,0)$. A word satisfies all the contacts exactly when it satisfies all the pivots. A single contact in isolation is insufficient to draw that conclusion.

[PortCode](lean/Odd/PortCode.lean) and [PortSide](lean/Odd/PortSide.lean) use $r\ge6t+2$ and $r\ge2t^2$. Mark a side $x$ if $x>rp$. The necessary pair inequality $xq+yp\le2rpq$ prevents both sides of a cut being marked. If neither is marked the two demands are zero. Otherwise record the marked cap $p$ and the demand $D=[y-bq]_+$ with $b=2r-m(x,p)$. Put $h=\lceil x/(2r)\rceil$. Then $h\le p<2h$ and the contact gives $D<p$.

* When $D=0$, use the number $p-h$.
* When $D>0$ and $b\ge p$, use $p$. The other datum is $(y-1)\bmod b+1$.
* When $D>0$ and $b<p$, the bounds $p\le2t$ and $p^2\le2r$ give $p=h$. Use $2h+D$.

The opposite side reads from the other end. When a side is marked, $x+y\le d+p$ implies the two ceilings sum to at most $\lfloor3t/2\rfloor+2$. There is room for a neutral symbol. Any compatible pair of readings bounds the actual demand, and actual words admit readings giving equality. [PortGraph](lean/Odd/PortGraph.lean) proves both translations, including periodic wraparound.

[PortDual](lean/Odd/PortDual.lean) proves that a failure has a witness of length at most

$$(2d+1)^2\big(3(\lfloor3t/2\rfloor+2)+1\big).$$

The symbol counts drop from 601 to 43 for $t=8$ and from 757 to 46 for $t=9$. `Port.compression` compares the two formal state bounds. Even the new graph has 12,947,073,641,163 vertices at $(11432,8)$ and 1,340,815,065,756,814 at $(99980,9)$, counting all syntactic vertices. We did not allocate these graphs.

Reversing the widths and the cut code gives an involution $v\mapsto\bar v$. An edge $v\to w$ with central width $y$ reverses to $\bar w\to\bar v$ at the same cost. A potential $f$ for the ordinary difference inequalities gives $A(v)=f(v)-f(\bar v)$. The exact dual requires $A(\bar v)=-A(v)$ and $A(\bar v)+A(w)+2y\ge2rt$. The converse follows by summing along a closed walk.

## Exact windows and interval prices

[PortFrame](lean/Odd/PortFrame.lean) proves that each three-cap transition in a bounded word occurs in a bounded word of period six. Take the five widths

$$\ell=d+p-x-y,\quad x,\quad y,\quad z,\quad h=d+w-y-z$$

and append $2d$ cyclically. The exterior excesses become $d+\ell+x$ and $d+h+z$. They dominate their former values because the displaced neighbours were at most $2d$. The new outer layers each use one slot and the added layer uses at most two. This gives an exact predicate `Frame` with three contact checks and an equivalence with occurrence in a six-layer word. The deficit of a long word need not be preserved by this completion.

Fix an upper reference rank $H$. Translate a width $x$ at $r$ to $x+(H-r)t$ and retain its cap. At translated letters $a,b,c$, an active transition at rank $r$ is one that occurs in a six-layer word there after undoing the translation. By [PortPrice](lean/Odd/PortPrice.lean), at each fixed rank in the band, $B(r,t)$ is equivalent to the existence of a real function $P$ of two such letters satisfying

$$P(a,b)+Ht\le P(b,c)+b_{\rm width}$$

at every active triple. Necessity follows by choosing a consistent cut code for each adjacent pair and using half the integer dual. Sufficiency follows by summing around any deficient word. Hence the local test includes only transitions with a genuine periodic completion at the tested rank.

[PortInterval](lean/Odd/PortInterval.lean) proves a sufficient certificate on $[L,H]$. Take $P_r=A+rB$ and test each translated triple only at its **least and greatest active ranks** in that interval, skipping empty sets. The margin is affine even if the active set has gaps. `ends_iff` gives equivalence to all the inequalities for this ansatz. Affine dependence itself is an extra restriction across ranks. We have no feasible global $A,B$ for the unresolved ranges.

In fact [PortResidue](lean/Odd/PortResidue.lean) proves the following exact domains for all $r\ge193$. The coordinates in the second column are offsets from $rt$.

| $t$ | Offsets | Caps | Active exactly when |
|---|---|---|---|
| 8 | $(0,0,4)$ | $(6,12,8)$ | $3\mid r$ |
| 9 | $(0,0,9)$ | $(6,18,9)$ | $2\mid r$ |

The auxiliary [ranks.py](lean/tools/odd/port/ranks.py) first clips the rank interval by positivity, individual sizes and pair constraints. On residue classes with step $\operatorname{lcm}_{v=p,q,w}v/\gcd(v,t)$, all three slot counts are affine. In an outer demand the multiplier of the available slots can be replaced by $2d(H)$, since both this constant and the actual exterior cap dominate the outer width. The demand is zero with any available slot and equals the width with none. Expand the two positive parts into four inequalities, then intersect integer intervals. The number of residue classes can still reach the length of the interval. This program is a diagnostic. The kernel proofs of the domain examples, interval principle and paths are independent of it.

## Why a common centred price fails

[PortWalk](lean/Odd/PortWalk.lean) checks a path with equal first two letters and equal last two letters. The ranks may change at each step. For each step both orientations have a six-layer completion. Applying a single common price in both directions cancels the endpoint terms. This would require the sum of the interior offsets from $rt$ to be nonnegative.

The two paths have interior sum **−1** each. Start with two identical offsets $A$. Repeat each triple of caps the indicated number of times, then append a final cap of 1. Recover every next offset by $Z=q-t-X-Y$ at the middle cap $q$. The last two letters agree.

| $t$ | $A$ | Triples and repetitions | Interior length |
|---|---:|---|---:|
| 8 | 995 | $(12,12,1)^{121}(10,13,1)^{21}(8,14,1)^{30}(8,13,1)^{45}$ | 650 |
| 9 | 1019 | $(14,14,1)^2(14,13,1)^{96}(12,14,1)^{66}(9,15,1)^{49}$ | 638 |

[Data8](lean/Odd/PortData8.lean) and [Data9](lean/Odd/PortData9.lean) supply the ranks and next letters. Lean evaluates the full paths by kernel reduction. `Port.obstruction_band` rules out such a common price on every interval containing $[193,249]$. `Port.fixed8` and `Port.fixed9` prove no single rank fits either path, even allowing arbitrary starting indices and periods. In each path one adjacent pair requires $r\ge249$ and another requires $r\le194$. **Neither path is a graph counterexample.**

The exploratory search first considered repeating triples. Within a run of $(p,q,w)$ the first two offsets change by $(w-q,p-w)$ per repetition. A search over angular directions suggested controls along the boundary with $w=1$. The optional [search.py](lean/tools/odd/port/search.py) re-solves the integer run-length problem for the four selected controls in each case. It enforces the two equal end cuts and a negative interior cost. It proposes ranks via conservative pair bounds at both ends of each run and separately at junctions. The [local run](out/odd-v16/search.txt) reproduced both sets of counts. The optimiser has no role in the Lean proofs. Neither the controls nor the intervals are claimed optimal.

## A fixed-rank inequality for arbitrary lengths

[PortSector](lean/Odd/PortSector.lean) and [PortPassage](lean/Odd/PortPassage.lean) apply to any actual word at $r\ge193$ and $t=8,9$. Take $m\ge1$ consecutive disjoint triples $(x_j,y_j,z_j)$ with excesses $(p_j,q_j,w_j)$ and let $x_m$ be the following width. Indices start at zero. Assume

* $x_0=y_0$, $p_0=q_0\le t+5$.
* $z_{m-1}=x_m$, $w_{m-1}=1$, $q_{m-1}\le2t-3$.
* Each triple has $x\le y$, $q>t$, $p\le q+1$. For $t=9$, if $q=14$ and $w=1$ also require $p\ge5$.

Then the $3m-1$ widths from $y_0$ through $z_{m-1}$ have mass at least $(3m-1)rt$. The two mixed paths satisfy these shape conditions. The fixed-rank hypothesis is essential.

To see the charge, eliminate the widths in the two pair inequalities. One obtains $3t<2q$ or $3t(p+q)<2q(2p+w)$ or $2q<w$. For example if $p+w>q$ and $w\le 2q$, use multipliers $2q-w,p+q$ on the two pair bounds and $q(p+w-q)$ on $x\le y$. The small remaining integer check proves

$$12p+111q+63w\ge186t.$$

Write $z_{-1}=z_0$. The triple equations and $p_0=q_0$ give $p_j+z_j=q_j+z_{j-1}$ and $x_{j+1}+q_j=x_j+w_j$. Thus

$$186tm+63x_0+12z_{m-1}\le186\sum_j q_j+63x_m+12z_0.$$

The final pair gives $y_{m-1}+q_{m-1}z_{m-1}\le2rq_{m-1}$ with $y_{m-1}+2z_{m-1}=d+1$. The endpoint assumptions imply $123x_0+12z_0+51z_{m-1}\le186rt$. Combining these inequalities gives the asserted interior mass bound.

There is no proof that an arbitrary failure decomposes into such passages. The ordering may change without equality, and the final low cap or the bound on $p-q$ may fail. Four local patterns at $t=9$ with $q=14,w=1,p\le4$ are excluded from the charge. The remaining work is to pay for transitions outside the passage hypotheses, or to construct rank-dependent prices satisfying the exact active endpoint tests. The two obstructions apply to constant centred prices only.

## Reproduction and sources

Use the pinned Lean and Mathlib versions and Python 3.10+ in `lean/`. Fetch the Mathlib cache with `lake exe cache get` on a fresh checkout. A C++17 compiler is used to prepare the inherited inputs. The following commands build the ordinary target, the new proof and the residue module, check the unchanged inventory, compare the regenerated paths, run the diagnostic and audit, and replay the new modules.

~~~sh
bash tools/odd/build-v16.sh
bash tools/odd/audit-v16.sh
bash tools/odd/replay-v16.sh
python3 tools/odd/rim/query.py 193 9
python3 tools/odd/port/ranks.py 193 249 8 0 0 4 6 12 8
python3 tools/odd/port/ranks.py 193 249 9 0 0 9 6 18 9
~~~

For the optional search run `python3 tools/odd/port/search.py`. The logged run used NumPy 2.3.5 and SciPy 1.17.0. [Build](out/odd-v16/build.txt) used cached dependencies. It retains the commands, prepare digests, new modules, totals and warning counts. [Audit](out/odd-v16/audit.txt) records 72 transitive axiom reports, restricted to the standard Lean axioms, and 23 kernel examples. The [replay](out/odd-v16/replay.txt) was run in two batches, with the residue module last. Local verification does not imply independent review.

For repeatable layers and prior finite search see [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626). The earlier [Kitamura](https://github.com/KitaKen1/erdos-612-lean) rank-two proof and [Chen–Chen](https://arxiv.org/abs/2609.03346) large-degree results retain their prior scope. This update uses the repository's existing five-width reduction and does not claim priority for those antecedents.
