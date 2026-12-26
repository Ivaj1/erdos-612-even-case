# Erdős 612(ii) · v27 checkpoint

Astra Max generated these results and supplied the build and replay logs. The [v26](PART-II-V26.md) inventory is unchanged. For the public checkout and input bundle use [the reproduction guide](REPRODUCE-V27.md).

## Result and scope

The kernel rules out **one independent affine price per ordered pair of excesses and full weak order of the centred widths**, for every rank in each of two infinite ranges. It also gives quantitative constraints on changes of price between ranks. These are obstructions to compact proofs. No new pair is promoted to a kernel proof of the graph bound.

For fixed integers $r\ge2$, $t\ge1$, $d=t(3r-1)$, write $D(r,d)$ for the existence of $C\in\mathbb R$ and $N\in\mathbb N$ such that every finite connected $K_{2r+1}$-free graph of order $n\ge N$ and minimum degree **equal to** $d$ satisfies
$$\operatorname{diam}(G)\le \frac{3r-1}{rd}n+C.$$
The precise definition is [Eventual](lean/Odd/Eventual.lean). The candidate affirmative rule from v18 is the disjunction of $r=2$, $t\le9$, $t=10$ with $r\le9$ or $r=12$, $t=11$ with $r\le15$, $r\le7$ with $t\le13$, $r\le6$ with $t\le14$, $r\le4$ with $t\le16$, and $r\le3$ with $t\le21$. In particular the two nonmonotone exceptions at $r=10,11$ are retained.

[E612.Odd.Wide.original](lean/Odd/WideFinish.lean) proves the graph equivalence on the complement of the following intervals. `Wide.exact_reduction` reduces the unrestricted equivalence to their conjunction. All 439 positions have affirmative external certificates.

| $t$ | Inclusive $r$ | Count | Best graph evidence |
|---:|---:|---:|---|
| 8 | 46–85 | 40 | Exact C11 |
| 9 | 42–192 | 151 | Exact C11 |
| 9 | 208–455 | 248 | Exact block certificates, 63 intervals |

The [inventory](out/odd-v27/inventory.json) pins the unchanged [v26 intervals](out/odd-v26/intervals.csv), [catalog](out/odd-v26/catalog.json) and binary manifest. Of the 6,906,875 historical positions, 6,906,436 have kernel proofs, 439 have external evidence only, and none are unknown. The external verification from earlier checkpoints was not rerun.

## A uniform obstruction at a single rank

The new public names below have prefix `E612.Odd.Chamber`. By [Jump.price_iff_all](lean/Odd/JumpFrame.lean) and `eventual_iff`, $D(r,d)$ is equivalent to the existence of an unrestricted price $P$ satisfying `Port.Good H r t P` for any chosen $H\ge r$. Letters carry a width and an excess. At reference rank $H$ a width is translated by $(H-r)t$. For a cut $(a,b)$, set $X=a_1-Ht$, $Y=b_1-Ht$, $Z=-X-Y$. This $Z$ is a coordinate for the cut. The actual next width also depends on the excess.

[Key and value](lean/Odd/Chamber.lean) give each ordered pair $(a_2,b_2)$ and each weak order of $X,Y,Z,0$ its own real affine function of $a_1,b_1$. All six comparisons are recorded. Ties have separate parameters. There is no continuity, symmetry, finite cap on the excesses or sharing of parameters across ranks.

* [no_planes](lean/Odd/ChamberFinish.lean) rules this class out for **every** $r\ge42$ at $t=9$ and **every** $r\ge46$ at $t=8$, for all $H\ge r$. These are sufficient starting points for the obstruction. No claim of minimality is made.
* `all_remaining` specializes this to all 439 positions. `obstructed` and `must_split` give a stronger finite test. The model cannot even reproduce the sum of the two reflected transfers on every supplied contact. Arbitrary symmetric additions to the price do not help. For the unrestricted regional formulation of v26 the test concerns the resulting price, including any correction.
* `graph_iff` keeps the exact graph equivalence when requiring the witness to escape the model on the sample. `positive_control` proves that a good price exists at $(193,9)$ even though no such plane model works there. This prevents interpreting the obstruction as a graph counterexample.

### How the proof works

At $H=r$, write the three letters as $(x,p),(y,q),(z,w)$. They obey $x+y+z=t(3r-1)+q$. Set $F(a,b)=P(a,b)-P(b,a)$. The two orientations of a valid six-layer contact imply
$$F(a,b)-F(b,c)\le 2(y-rt).$$
Multiply rows by nonnegative weights. If each key has zero total signed weight and both signed first moments vanish, every affine expression cancels. A strictly negative weighted sum on the right is then impossible. This dual certificate need not constitute a walk. Its contacts occur separately, each at the same fixed rank.

Take $r=r_0+n$, $n\ge0$. A row has widths $(x+ni,y+nj,z+nk)$, fixed excesses and weight $W+nV$. The [ray lemma](lean/Odd/ChamberStep.lean) checks positivity and outer boundaries, $i+j+k=3t$, and the inequalities
$$xq+yp+pq\le 2r_0pq,\qquad iq+jp\le 2pq$$
and their counterparts for $(z,w)$ against $(y,q)$. They hold along the entire ray. For $m=\lceil y/q\rceil$ at the current rank, $mq\le y+q$ gives $x\le(2r-m)p$, and likewise on the right. The proof also turns the inequalities around to handle the outside contacts of `Port.Frame`. These are **sufficient** conditions with rounding room. They are never substituted as necessary conditions for the graph problem. [Port.check](lean/Odd/PortWalk.lean) supplies both exact orientations.

Each centred comparison keeps its sign as $n$ grows, with zero increment required for a tie. For any fixed choice of planes the signed ledger and the cost are quadratic in $n$. [uniform](lean/Odd/ChamberPolynomial.lean) proves the identity from three evaluations at $0,1,2$. A plane at any target rank can be substituted after proving this identity. No regularity in $r$ is needed. A binary tree groups entries to save memory. Its leaves compare full keys even on an index collision.

| Source | $r_0$ | Rows | Ordered keys | Nonzero $W$ | Nonzero $V$ |
|---|---:|---:|---:|---:|---:|
| [run9](lean/Odd/ChamberNine.lean) | 42 | 332 | 151 | 117 | 272 |
| [run8](lean/Odd/ChamberEight.lean) | 46 | 526 | 218 | 234 | 416 |

The search used linear programming to select a sparse support, followed by a rational nullspace calculation, clearing denominators and removing the common factor. In particular the slopes of the weights are variables. The data needed to verify the answer consist solely of the integer tuples in the Lean files. The optimizer and the support search have no role in the proof. A separate [integer checker](lean/tools/odd/chamber/check.py) reads the tuples, expands the eight polynomial coefficients per key directly, checks both orientations at four ranks and checks the constant negative cost. The kernel checks all ranks.

## Five cuts in a single region

[ChamberChord](lean/Odd/ChamberChord.lean) uses different witnesses to test rank dependence, including changes to a common arbitrary nonlinear base. Write $F_r$ for the reflected price at reference $H$. Each walk starts and ends on diagonal cuts. Its centred mass is $-4$. At each rank change let $D_i=F_{r_i}-F_{r_{i+1}}$. Telescoping on the four fixed-rank segments gives $8\le\sum_i D_i(C_i)$. **The ranks change**, so the walk itself makes no claim of fixed-rank realizability.

| $t$ | Rank sequence, starting at $H$ | Steps | Equal excess $p$ | Centred switch cuts $C_i$ |
|---:|---|---:|---:|---|
| 9 | 56, 52, 48, 42 | 125 | 14 | $(-5,465),(-114,549),(-240,622)$ |
| 8 | 61, 56, 52, 46 | 140 | 12 | $(-28,471),(-138,549),(-246,612)$ |

Let $m=p-t$. The probes $A,B$ have $X=-1,-351$ respectively and $Y=m-2X$. Both probes and all three switches have $-X-Y<X<0<Y$ with the same excesses. At each of the four ranks, contacts $(a,a,b)$ and $(a,b,a)$ give $-2X\le F_r(a,b)\le Y$ at each probe. Put $k_i=(Y-X)(C_i)-(Y-X)(A)$, increasing and strictly between $0$ and $1050$. The probe disparity difference is $1050$. For
$$R_i=1050 D_i(C_i)-(1050-k_i)D_i(A)-k_iD_i(B)$$
the bounds on the probes and telescoping imply $\sum_i R_i\ge8400-m(1050+k_3-k_1)$. Theorems `Chord.chord9` and `Chord.chord8` prove lower bounds of **1190** and **2764** respectively, without a model assumption.

If on its own three cuts $A,B,C_i$ each $D_i$ has form $\alpha_i+\beta_i(Y-X)+u_i(2X+Y)$, the normal coefficients must satisfy
$$1050(450u_1+316u_2+137u_3)\ge1190\quad(t=9),$$
$$1050(411u_1+269u_2+116u_3)\ge2764\quad(t=8).$$
These are `Chord.normal9` and `Chord.normal8`. Since a common base cancels, `Chord.no_gap9` and `Chord.no_gap8` already exclude a common arbitrary base with changes affine in disparity alone on these triples of cuts. No product correction is assumed. A rank-dependent correction involving a second coordinate may escape this test.

## Reproduction and audits

Overlay the changes on the v26 commit above. An alternative is the v23 source tree with the v24, v25, v26 and v27 changed-file ZIPs unpacked in that order. Keep the pinned Lean 4.37.1 and Mathlib lock, Python 3.10+ with assertions enabled, Bash and the C++17 compiler used by v26. From a clean source checkout run

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v27.sh --prepare
export LEAN_NUM_THREADS=1
lake env lean OddChamberTests.lean > /tmp/odd-v27-audit.txt
python3 tools/odd/check_v27.py /tmp/odd-v27-audit.txt
bash tools/odd/replay-v27.sh
~~~

For the existing prepared v26 workspace use `bash tools/odd/build-v27.sh` followed by the same audit and replay. The exact Lake target is `LEAN_NUM_THREADS=1 lake build Odd.ChamberFinish`. A default build omits this target. For the two independent data checks and graph queries use

~~~sh
python3 tools/odd/chamber/check.py
python3 tools/odd/wide/query.py --check
python3 tools/odd/wide/query.py 42 --d 1125
python3 tools/odd/wide/query.py 193 9
~~~

The first graph query returns external C11 evidence. The second returns a kernel proof. [OddChamberTests](lean/OddChamberTests.lean) includes both endpoints of the residual intervals and a specialization at rank one million.

**No new binary input is needed.** The [complete manifest](lean/tools/odd/wide/binary-inputs.csv) records the 71 inherited direct inputs, 1,268,042,916 bytes, and the two upstream reserves. Paths, lengths, consumers and SHA-256 were checked. See [v26](PART-II-V26.md) and the [extraction manifest](lean/tools/odd/gully/extraction.json) for reconstruction. Lake does not track binary changes read by the elaborator. After a change, restore the correct pinned input or regenerate it, then run `bash tools/odd/build-v27.sh --fresh` plus the audits on a machine with room to rebuild. The fresh mode invokes the v26 clean project build after input checks. A digest mismatch is a failure. This run reused historical build products and did not repeat a full clean build.

* [Build](out/odd-v27/build.txt) and [profile](out/odd-v27/profile.txt) report a serial incremental run, four CPU cores by quota and 16 GiB of RAM. The completed data modules took 39 and 59 seconds in Lean for $t=9,8$ respectively. The corresponding Lake invocations took 53.803 and 73.364 seconds, peaking at 5,015,712 and 5,347,192 KiB RSS. The last checked wrapper took 32.963 seconds on the prepared tree. Lake listed 22,077 jobs including cached work. Historical imports still emit repeated diagnostics.
* [Audit](out/odd-v27/audit.txt) has 52 transitive reports, using at most `propext`, `Classical.choice` and `Quot.sound`, and 11 examples. [leanchecker](out/odd-v27/replay.txt) replayed all seven new library modules in 187.610 seconds with 4,229,752 KiB maximum RSS. Both checks exited successfully.
* The seven proof sources total 378,004 bytes. The new build files total 60,976,923 bytes, including 10,505,136 bytes of compiled Lean modules and 47,045,513 bytes of regenerable `.lake/build/ir/Odd/Chamber*.setup.json` descriptions. No files were removed. About 178 MiB was free before packaging. The setup descriptions are optional staging candidates after archiving and verifying copies. Preserve sources, certificate data, repository history, hashes, traces, compiled modules and dependency caches. There was no bulk fallback run.

## Where to resume

A finer decomposition must break at least one aggregate cancellation in each relevant fixed-rank sample. One inexpensive screening step is to split by a proposed internal frontier, group the four signed cuts per row by the new key, and recompute signed counts and moments. If all still vanish, discard that partition at that rank. If a moment survives, test feasibility on the sample first. The chord lower bounds are also mandatory for any shared family. In particular, test an independent dependence on $2X+Y$ inside the identified region in addition to $Y-X$. Passing these tests gives no positive verdict by itself. Coverage of every active transition, with boundary labels and rank fibres, would still have to be checked by [Radial.regions_iff](lean/Odd/RadialRegions.lean) or the equivalent exact criterion.

The alternative of direct checking still requires the 191 C11 proofs plus the 63 remaining streams. The v26 planning figures for the latter are 1,320,816,130 input bytes and 6–10 GiB of additional working room over an established build. They are estimates. The current volume cannot stage that work safely. The obstruction proved here is mathematical and persists even with unlimited storage for the same class of planes.

See the earlier reports for Kitamura, Chen–Chen and Cambie–Jooken. [UDG4PB by ToskElCalcetin](https://erdosproblemaday.com/submission/udg4pb) cites Ivaj's twelve pairs in part (i) and concerns a uniform lower bound on the minimum degree. Here the minimum degree is fixed exactly. The reported VERIFIED reviews of [part (i)](https://erdosproblemaday.com/submission/32w5a4) and [part (ii) v3](https://erdosproblemaday.com/submission/rt6fpu) do not cover this checkpoint. Their status was supplied by Ivaj and was not rechecked here.
