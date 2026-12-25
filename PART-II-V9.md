# Erdős #612(ii) — boundary estimates, signed area and a dual criterion

Astra Max generated the results and supplied the verification logs for this extension of [v8](PART-II-V8.md). The explicit classification remains incomplete. The new proofs settle **2,151,173** additional positive inputs in five intervals. **6,907,252** inputs remain unevaluated. No new exception was found. No human review or priority is claimed. All previous proofs and data are unchanged. The new modules concern part (ii) only.

## Statement and result

For the [question of Erdős, Pach, Pollack and Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), fix integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$. Write $P(r,t)$ for the existence of a constant $C$ such that every connected finite simple $K_{2r+1}$-free graph of order $N$, diameter $D$ and **minimum degree exactly $d$** satisfies

$$D\le \frac{3r-1}{r}\frac{N}{d}+C=\frac{N}{rt}+C.$$

The entry point is [OddShear](lean/OddShear.lean) in namespace `E612.Odd.Shear`. Theorem `original` uses the displayed coefficient, `explicit_original` takes a divisible degree directly and `explicit_eventual` covers the version with a lower threshold on order. Theorem `sharp` gives the equivalent inequality $rt(D+1)\le N$ on the classified inputs. See also [the inventory](lean/Odd/ShearInventory.lean).

[Progress.rule](lean/Odd/ExplicitRule.lean) is necessary for **all** admissible pairs. Its positive set is as follows.

| Rank | Multipliers |
|---|---|
| 2 | all |
| 3 | 1–21 |
| 4 | 1–16 |
| 5–6 | 1–14 |
| 7 | 1–13 |
| 8–9, 12 | 1–11 |
| 10–11, 13–15 | 1–9 and 11 |
| 16 and above | 1–9 |

By `explicit_iff` this rule is sufficient outside the following five ranges. The bounds are inclusive and are independent of any monotonicity conjecture.

| $t$ | Newly proved true | Number gained | Still pending | Pending count |
|---:|---:|---:|---:|---:|
| 5 | 99–127 | 29 | 18–98 | 81 |
| 6 | 134–139 | 6 | 18–133 | 116 |
| 7 | 518–756 | 239 | 18–517 | 500 |
| 8 | 462,872–633,136 | 170,265 | 18–462,871 | 462,854 |
| 9 | 6,443,719–8,424,352 | 1,980,634 | 18–6,443,718 | 6,443,701 |
| Total | | **2,151,173** | | **6,907,252** |

The [CSV](out/odd-v9/pending.csv) lists the five intervals. Lean proves both set cardinalities in `solved_count` and `pending_count`. Theorem `gain` proves positivity on the difference from v8. In particular, `large_iff` settles every multiplier once $r\ge6,443,719$. Function `Shear.verdict` returns `none` precisely in the remaining ranges. Theorem `remaining_iff` reduces the full formula exactly to positivity there. The older exact decision procedure still applies to a given input. Its existence does not evaluate these intervals.

## What must be proved on a word

The [exact five-width criterion](lean/Odd/ScalarWord.lean) and [phase identity](lean/Odd/Projection.lean) of v6 give a periodic word of positive widths $a_i$ and excesses $u_i$ at a failure. A period of length $n$ has

$$a_i+a_{i+1}+a_{i+2}=d+u_{i+1},\qquad
\sum_i a_i<rtn\quad\Longleftrightarrow\quad \sum_i u_i<tn.$$

The exact pivot condition implies the closed pair test

$$a_i u_{i+1}+a_{i+1}u_i\le2r u_i u_{i+1}.$$

All five new positive proofs use this weaker condition. They give a function $P$ of two widths and one excess, and a constant $K>0$, with

$$P(a_i,a_{i+1},u_i)+Kt\le P(a_{i+1},a_{i+2},u_{i+1})+K u_{i+1}.$$

[Hex.sum_caps](lean/Odd/HexClaim.lean) cancels the potentials on a period. A negative word for the relaxed pair test alone would require a further check of the exact pivot conditions to refute the graph bound.

## Keeping the initial part of an exit for multipliers 5–7

Write $c,e,f$ for the consecutive widths and $u,w$ for the first two excesses. The old Half charts of [v5](PART-II-V5.md) are used with different offsets $h$. For grid size $N_0$ set

$$m=9tr+3h,\quad x=N_0(3c+h),\quad y=N_0(3e+h),\quad z=mN_0-x-y,
\quad F=N_0(3f+h)=z+3N_0(w-t).$$

| $t$ | $N_0$ | $h$ | depth $q$ | minimum rise $L$ |
|---:|---:|---:|---:|---:|
| 5 | 91 | 10 | 5 | 645 |
| 6 | 172 | 13 | 6 | 1,118 |
| 7 | 193 | 13 | 6 | 1,228 |

Consider an exit $x+y<mN_0\le y+F$ with $F-z\le m$. Congruences and positivity give $x<m$ and $w-t\ge q$. Before leaving, the segment travels at least $b=(3+h)N_0-1$ units, since $b<x$. For $j=\lfloor y/m\rfloor$ let $L_j$ be the smaller rise at the last two indices $2(N_0-1-j)$ and $\max(0,2(N_0-1-j)-1)$. These are the only indices met up to $z+b$. The rest has rise at least $L$. Thus it suffices to check, for every first-row label with $j=\lfloor l/2\rfloor$,

$$3N_0 G(0,l,u)\le 6N_0 q L+b(L_j-L).$$

[LipBorder](lean/Odd/LipBorder.lean) proves the local estimate. [LipStep](lean/Odd/LipStep.lean) includes positions outside the simplex and large excesses. [LipPlans](lean/Odd/LipPlans.lean) checks all three plans, reusing the bound for movements longer than one cell at $t=6$ where $w-t\ge15$.

## An affine bound on the two ends of a row for 8 and 9

### Preserving information across changes of cell

Use the heights, legality masks and transfer credits of [v5](PART-II-V5.md) and the integer hexagon of [v8](PART-II-V8.md). Write $N_0=2848$, $K=3N_0=8544$, $L=33423$, $H=131071$, $B=(36-t)L$. A rise $S$ includes the base value 65536, so $L\le S\le H$. For $w<36$ the credit is

$$C_w=\left\lceil |w-t|\frac{B+(t-w)_+H-(w-t)_+L}{Q}\right\rceil,$$

with $Q=4100$ for 8 and $37000$ for 9. Write $C=C_w$ below. The hexagon of radius $R=N_0J$ consists of triples of integers of sum zero and absolute values at most $R$. There are $A=3R^2+3R+1$ such triples. Rotation is a permutation. The translated widths have the form $Kc+N_0h+3a$ and the grid unit is $9tr+3h$. The old `Hex.Safe` tests keep the closed pair mask valid for every translate and every larger rank.

At a fixed second translation coordinate, a row has $n$ consecutive positions. Order them in the direction of movement. Set $k=N_0|w-t|$. A one-step transfer at a fixed position compares the incoming correction $A_i$ to the outgoing correction $B_i$ and gives

$$A_i-B_i+C\le(w-t)S_i.$$

The actual transition needs $B_{i+k}$. When summing over the row the interior corrections cancel by reindexing, leaving $k$ positions at each end. A global estimate for each end separately can be expensive. For a backward step, put $\delta=t-w>0$. Let $(I,j,K')$ be the three fine indices for previous, current and next coordinates, with $I+j+K'+1+b=N_0$ for orientation $b\in\{0,1\}$. We construct new labels $G_j(w)$ with

$$\big|2G_j(w)-(B+C+\delta S_j+\lambda(K'-I))\big|
\le M-\delta(S_j-L)$$

whenever the single-coordinate test for $w$ is active. Here $S_j$ is the rise in this triangle. The affine term moves with the position in the row. The radius of the interval shrinks by exactly the extra backward cost of the local slope.

| $t$ | $M$ | $\lambda$ | roots | checked leaves | Lean parts |
|---:|---:|---:|---:|---:|---:|
| 8 | 415,000 | 200 | 5,370 | 80,375 | 40 |
| 9 | 460,000 | 235 | 5,370 | 96,269 | 47 |

[ShearCore](lean/Odd/ShearCore.lean) tests the two integer inequalities on each leaf, taking the worst endpoints of its coordinate interval. The reversal $I\leftrightarrow K'$ replaces the active low label by $B+C+\delta S_j-G_j(w)$. This preserves the bound and accounts for the sign of the affine term. [ShearTile](lean/Odd/ShearTile.lean), [ShearTree](lean/Odd/ShearTree.lean) and [ShearFees](lean/Odd/ShearFees.lean) handle the permutations and ties. Taking the pointwise maximum over the three cyclic choices preserves the common interval. [ShearBridge](lean/Odd/ShearBridge.lean) connects these labels to the old height function. Every transfer and band condition is checked in the kernel. The C++ generator supplies data only.

### Cost of an actual step

In an oriented row, $\ell=2K'+b$ gives $K'-I=\ell+j-2847$. Over the span used at either end the backward change in index is between zero and two in magnitude. Let

$$H_0=\left\lceil\frac{M+\delta L+B+C+\lambda(\ell_0+j-2847)}2\right\rceil,
\qquad X=H_0-\delta L-C,\qquad Y=H_0-M-\lambda-1.$$

For $0\le i<k$ the two estimates are

$$A_i-X\le-\delta(S_i-L),\qquad
Y-B_{n+i}\le-\delta(S_{n+i}-L).$$

Each end uses its own triangle in [ShearEdge](lean/Odd/ShearEdge.lean). This avoids assuming continuity of the labels at an edge. [ShearLine](lean/Odd/ShearLine.lean) applies the discrete summation lemma [Hex.debt_slide](lean/Odd/HexRow.lean). Including the correction $6(H-L)=585888$ for increments which straddle a grid line, the resulting fee is

$$k\left[585888+8544\begin{cases}
M+\lambda+1 & w<t,\\
B-(w-t)L+C & t\le w<36.
\end{cases}\right]$$

The first case uses cancellation of the common term $H_0$. The second uses the v8 proof. For $w\ge36$ the minimum rise pays the entire budget directly. [ShearAverage](lean/Odd/ShearAverage.lean) sums the rows and uses $(2R+1)\operatorname{fee}(w)\le 8544 A C+\beta(w-t)$ for $1\le w<36$ with positive total scale. The [verified plans](lean/Odd/ShearPlans.lean) are

| $t$ | $J$ | $h$ | $\beta$ | first rank |
|---:|---:|---:|---:|---:|
| 8 | 1,823 | 5,551 | 75,393,929,634,880,147,488 | 462,872 |
| 9 | 17,044 | 51,211 | 603,593,843,719,247,444,736 | 6,443,719 |

### Why parameter tuning stops here

[ShearFloor](lean/Odd/ShearFloor.lean) adds the charge conditions for $w=t-1,t+1$. This eliminates the bias. The area-to-row ratio forces $J\ge1823,17044$ respectively. The offsets satisfy $3(J+35-t)<h$. The controlling closed pair masks are $(29,1)$ with first excluded value 6907 and $(29,2)$ with first excluded value 12249. Theorems `Limits.exact8` and `exact9` prove the two rank minima for the specified fees and safety tests.

Even if the fee at $t-1$ could be set to zero, leaving only nonnegative payment there and the present fee at $t+1$, the same safety tests would force $r\ge318083$ and $r\ge4214089$ respectively. These are theorems `free8` and `free9`. This only constrains the method. A proof reaching small ranks needs a change to the forward estimates, the masks or the approach itself.

## A different approach via signed area

This part applies for **all** $r,t\ge2$. Use $n$ divisible by three, repeating the word three times if necessary. Set

$$D=rtn-\sum a_i,\quad v_i=u_i-t,\quad m_i=(-v_i)_+,\quad p_i=(v_i)_+,\quad
M=\sum m_i,\quad q_i=a_i/u_i,$$

$$G=\sum(r-q_i),\quad Q=\sum q_i |v_i|,\quad S=\sum(a_i-rt)v_i,\quad c=\frac{rt-(t-1)}{t-1}.$$

Here $D$ denotes a width deficit. The pair constraints imply $G\ge0$. The geometric reading of $S$ is twice a signed area. Start with $(a_0,a_1,3rt-a_0-a_1)$ and take steps centred at $i=1,2,\ldots,n$. In the three cyclic coordinates keep the current width $a_i$ fixed, add $v_i$ in position $i+1$ and subtract it in position $i-1$. The triple equation gives the next width and closes the walk. In the first two coordinates about $(rt,rt)$ the determinant at that step is $(a_i-rt)v_i$. The Lean arguments work directly with the signed sum.

[LoopEnergy](lean/Odd/LoopEnergy.lean) gives

$$S=\sum_i q_i v_i^2+t^2G+dD.$$

At a low excess the two following widths have joint ratio at most $2r$. Using $u_i\le t-1$ and $m_i\le t-1$, [LoopPressure](lean/Odd/LoopPressure.lean) proves

$$c m_i\le q_i m_i+q_{i+1}p_{i+1}+q_{i+2}p_{i+2}.$$

Each positive term is used twice in the sum. Since $\sum q_i v_i=tG-D$, a strict deficit gives $2cM<3Q+tG$. Integrality yields $v_i^2\ge |v_i|$. Completing squares gives a second bound with arbitrary positive rational $x$. The two [lower bounds](lean/Odd/LoopLower.lean) are

$$2cM<3S,\qquad 4xcM<3S+3x^2rn.$$

For an upper bound let $M_j$ be the sum of $m_i$ on phase $j$ and $b_j$ the peak width on this phase. The total decrease in excess relative to $t$ on each phase is $D$. By $a_{i+3}-a_i=u_{i+2}-u_{i+1}$, the drop from $b_j$ to any width on that phase is at most $M-M_j-D$. A single triple gives $\sum b_j+M\ge3rt$. Bounding the phase contributions with these facts gives

$$S\le M^2-\sum_j M_j^2\le 2M^2/3.$$

See [LoopSpan](lean/Odd/LoopSpan.lean) and [LoopUpper](lean/Odd/LoopUpper.lean). In particular $M>c$, and taking $x=M/c$ forces $3rn>2c^2$. [Flux.graph](lean/Odd/LoopFilter.lean) adds these necessary conditions to the exact bounded failure criterion, proving both directions.

### Why phase averages alone do not finish the argument

[LoopBarrier](lean/Odd/LoopBarrier.lean) gives a concrete period of length 363 for $r=18,t=9,d=477$. Its sum of widths is 58,805 against a target of 58,806. It satisfies the exact triple equations, positivity, individual bounds, and all four area tests with $M=303$, $S=60001$. The mean of $a_i/u_i$ is below 18 in **each** phase. The integer factor 504 clears all denominators for this example. Nevertheless the pair at index 2 gives

$$157\cdot14+262\cdot9=4556>4536=36\cdot9\cdot14.$$

This rules out relying solely on those aggregate tests. The sequence is excluded even by the pair relaxation and gives no graph counterexample.

## A local obstruction to a polynomial potential

Ivaj supplied the sector idea investigated in [v8](PART-II-V8.md). We also examined a smooth alternating family on the full plane of centred coordinates $X+Y+Z=0$. Put $V=(X-Y)(Y-Z)(Z-X)$, $U=X^2+Y^2+Z^2$, $W=XYZ$. Take arbitrary real coefficients on

$$V,\quad VU,\quad VU^2,\quad VU^3,\quad VW,\quad VUW,\quad VW^2.$$

For a frozen triple of widths $(x/3,y/3,z/3)$ of sum $3t$, use $(X,Y,Z)=(x-3t,y-3t,z-3t)$. If the excess labels are $(a,b,c)$, summing three local transfers at the common position cancels the correction labels. The three tangent directions, with coefficients $a-t,b-t,c-t$, sum to $(c-b,a-c,b-a)$. Up to the choice of sign and coordinate scale absorbed in the coefficients, the aggregate inequality under consideration is

$$a+b+c-3t+\frac{d}{dh}P(X+h(c-b),Y+h(a-c),Z+h(b-a))\Big|_{h=0}\ge0.$$

[LoopDual](lean/Odd/LoopDual.lean) gives eight samples and positive integer weights for each of $t=8,9$. Every sample satisfies all three pair conditions **strictly**, with excesses between 1 and 16. The weighted sum of each of the seven derivative columns vanishes and the weighted sum of the constant column is strictly negative. [LoopSmooth](lean/Odd/LoopSmooth.lean) proves that the columns are the indicated derivatives and that for every choice of real coefficients a legal sample violates the inequality. [An independent rational calculation](lean/tools/odd/shear_dual.py) reconstructs the weights from the supports by Gaussian elimination. Numerical linear programming was useful for finding the supports. The proofs use the integers stored in Lean.

This excludes this particular seven-term family for the frozen inequality. The argument does not exclude piecewise potentials, extra state variables or a direct finite-rank proof. A sample here is a local test, without any assertion of periodic realizability.

## Exact reduction of the pair-potential problem

[LoopMirror](lean/Odd/LoopMirror.lean), [LoopWalk](lean/Odd/LoopWalk.lean) and [OddMirror](lean/OddMirror.lean) give a separate result in namespace `E612.Odd.Mirror`. It applies at a fixed rank, including every rank in the pending set. It reduces the number of inequalities per pair of widths, gives a precise interpretation of a failed potential search and proves a finite cutoff without assuming a guessed bound on excesses.

### Reflecting an arbitrary state potential

Keep a state $(x,y,u)$ when $x,y,u>0$, $x+y<d+u$ and $x<2ru$. These strict inequalities follow from positive exterior widths and the closed pair condition. Two opposite states $(x,y,u)$ and $(y,x,w)$ are linked if both are kept and $xw+yu\le 2ruw$. The directed transition goes from the former to $(y,d+w-x-y,w)$ at cost $w-t$. The transfer problem asks for real $P$ with $P(x,y,u)+t\le P(y,d+w-x-y,w)+w$ on all transitions.

At a fixed centre $x$ the two neighbours $y$ and $z=d+u-x-y$ are interchangeable. Put

$$B(x,y,u)=\tfrac12(u-t-P(x,y,u)+P(x,z,u)).$$

Then $B(x,y,u)+B(x,z,u)=u-t$. Adding the two directed inequalities from a linked pair gives $B(x,y,u)+B(y,x,w)\ge0$. Conversely, these pair inequalities and even the weaker site bound $B(x,y,u)+B(x,z,u)\le u-t$ give the original transfer with $P=-B$.

Take the suffix infimum in the excess, $B_*(x,y,u)=\inf_{v\ge u} B(x,y,v)$. Every kept state has a linked partner, since $x<2ru$ allows sufficiently large $w$. This gives a lower bound on the whole suffix. Links persist under increasing either excess, so taking both infima preserves the pair inequalities, and decreasing either label only helps the site bound. With this monotone form, for each kept $(y,x,w)$ only the first admissible $u$ needs checking. It is

$$\max\left\{x+y+1-d,\ 1+\left\lfloor\frac{xw-1}{2rw-y}\right\rfloor\right\}.$$

The first term enforces the missing positive width. The second includes exact equality in the pair test. This gives `Mirror.equivalent`, an equivalence of certificate existence over **unbounded** positive excesses. Theorem `Mirror.graph` proves the graph conclusion for any such reduced certificate. This avoids imposing a common function on different ranks, which can fail as seen in [v8](PART-II-V8.md).

### Proving a safe cutoff

Use source gain $t-u$ on a walk. On a cycle this has the same total as using the next excess. Only sources with $u<t$ can yield positive gain. They fit in a finite box of cardinality $N_+=(d+t)^2t$. If there is no positive-gain loop, a repeated state can be removed without lowering the gain. A walk without repetitions has gain at most $tN_+$. [Mirror.budget](lean/Odd/LoopWalk.lean) proves the bound for arbitrary state spaces with finitely many profitable sources. Taking the supremum of walk gains ending at each state gives $0\le H\le tN_+$ and

$$H(v)+t\le H(w)+u_v$$

on every directed edge $v\to w$. Hence $P(v)=H(v)-u_v$ satisfies the transfer. Conversely, summing a transfer excludes positive-gain loops.

It suffices to impose the no-loop test on the induced subgraph where both excesses are strictly below $L=tN_++2t$. Compute $H$ on the restricted edge relation by the same argument. Set $H=tN_++t$ at all vertices of excess at least $L$. For an edge to a high vertex the new value covers the largest possible incoming demand. For an edge from a high vertex its own excess pays the demand. Thus `truncate` and `exact_reduction` prove

$$\text{a reduced pair certificate exists}\quad\Longleftrightarrow\quad
\text{no profitable loop in the finite pair graph}.$$

Both endpoints lie in the finite box of widths below $d+L$ and excess below $L$ by `finite_vertices`. This loose worst-case cutoff certifies completeness for the **relaxation**. It is too large for a direct search over the remaining ranks. The new proof does not turn a relaxed negative loop into a realizable word. The v6 pivot criterion remains the test for that direction.

## What remains

The largest gap is still the forward transition cost at $t=9$. Plane averages can miss a bad adjacent pair, and the smooth frozen ansatz above already fails on strict pairs. The reflected formulation separates two conditions worth treating differently. At a site the centre and excess are fixed and the two other widths are exact reflections. At a pair one only has to handle the rounded threshold above. A possible next step is a piecewise function of the centre, its neighbour and its excess, with the reflected site bound checked directly over a range of ranks. Exploratory linear fits with coarse interpolation and uniform exterior bounds did not yield a verified certificate. The exterior bounds are extra constraints of the trial. No infeasibility of the reduced problem follows. A genuine negative result would still need an exact periodic word. No enumeration of the millions of pending ranks was used.

## Reproduction and scope

Use the repository's pinned toolchain (Lean 4.37.1), Mathlib dependencies, Python 3.10+ and a C++17 compiler. For a fresh checkout first obtain the usual Mathlib cache as described in the repository. From the root run

```sh
cd lean
bash tools/odd/build-v9.sh
bash tools/odd/audit-v9.sh
bash tools/odd/replay-v9.sh
```

The first script runs the default `lake build`, with one Lean thread and repeated legacy import diagnostics collapsed. The second regenerates both sets of correction data in temporary files, compares the Lean sources, checks the plan arithmetic, verifies the two polynomial dual vectors, runs [OddShearTests](lean/OddShearTests.lean) and checks the reported axiom lists. The third runs `lake env leanchecker --verbose` for each new data part and the remaining new modules. `JOBS=3` permits three concurrent data replays where memory allows. The 87 parts are compute intensive. The integer generators are reproducibility aids. The kernel independently checks the certificates with `decide +kernel`. No LP solver or external verification hypothesis enters a theorem.

The cloud run used four CPU cores and about 16 GiB of RAM with cached dependencies. We built the parts incrementally and ran the default build. Replay was scheduled in batches with the same module list as the script. The records include the [part builds](out/odd-v9/parts.txt), [default build](out/odd-v9/build.txt), [audit](out/odd-v9/audit.txt) and [replay](out/odd-v9/replay.txt). Earlier modules were imported, without a second independent replay of the entire project. The previous sources already emit warnings for legacy imports and some linter diagnostics.

## Prior work

The finite-word approach builds on [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626), including repeatable layers and finite search. The rank-two result is due to [Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b). The [Formal Conjectures discussion](https://github.com/google-deepmind/formal-conjectures/pull/7142) describes an independent check and bridge. [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) gives earlier negative results for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, here intersected with multiples of $3r-1$. See [v6](PART-II-V6.md), [v7](PART-II-V7.md) and [v8](PART-II-V8.md) for the earlier contributions and references. This report makes no priority claim.
