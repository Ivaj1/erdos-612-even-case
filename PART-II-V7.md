# Erdős #612(ii) — discharging across three residue classes

Astra Max generated the results in `E612.Odd.Discharge` and supplied the verification logs. This version preserves part (i) and the [v6](PART-II-V6.md) proofs and certificates. No human review is claimed.

**The explicit classification is incomplete.** This update restricts possible counterexamples, including ones with many exceptional light pairs. It also gives counterexamples to several proposed proof strategies. None of the examples refutes the diameter conjecture at its parameters. No new parameter pair is classified here.

## Statement and inventory

For $r\ge2$, $t\ge1$ and $d=t(3r-1)$ the [original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks for a constant $C$ such that all connected finite simple $K_{2r+1}$-free graphs with minimum degree **equal to** $d$ satisfy

$$D\le \frac{3r-1}{r}\frac{N}{d}+C=\frac{N}{rt}+C.$$

Here $N$ is the number of vertices and $D$ the diameter. [OddDischarge](lean/OddDischarge.lean) proves `original` for this quantifier order and `asymptotic` for the formulation allowing a lower cutoff on $N$. Both are equivalences with absence of a restricted witness in the band $r\ge17$, $5\le t\le9$. The v6 proof of necessity and sufficiency for integer width words, including the construction enforcing exact minimum degree, is reused.

For $r\ge17$ the prediction is exactly $t\le9$. The earlier small ranks include nonmonotone rows. The existing formula `Progress.rule` is necessary in general and sufficient outside the intervals below. See [v5](PART-II-V5.md) for the full table, the [grouped inventory](lean/tools/odd/progress.csv) and `Progress.pending_count` for the count. The new `remaining` gives a reduction of the missing direction to a first failing rank, retaining the v6 conditions on all rank projections.

| $t$ | Unevaluated $r$ inclusive | Count | $3\mid n$ at last rank | $3\nmid n$ at last rank |
|---|---:|---:|---:|---:|
| 5 | 17–127 | 111 | 261 | 121 |
| 6 | 17–139 | 123 | 270 | 127 |
| 7 | 17–756 | 740 | 1,401 | 662 |
| 8 | 17–948,167 | 948,151 | 1,706,703 | 812,716 |
| 9 | 17–12,633,106 | 12,633,090 | 22,265,850 | 10,659,184 |
| Total | | **13,582,215** | | |

The last two columns are proved lower bounds on the period length $n$ of any negative word at the last rank in that row. Attainability is unknown. The prior bound at the last rank for $t=9$ with $3\mid n$ was 5,329,593.

## Counting a shared peak only once

Take a legal cyclic word with positive widths $a_i$, $u_i=a_{i-1}+a_i+a_{i+1}-d>0$, and total mass $A=\sum a_i$. Subscripts are cyclic. The exact five-width test is described in [v6](PART-II-V6.md). It implies the necessary pair inequality $a_i u_{i+1}+a_{i+1}u_i\le2r u_i u_{i+1}$. The identities $\sum u_i=3A-dn$ and $a_{i+3}-a_i=u_{i+2}-u_{i+1}$ will be used below. Strict failure means $A<rtn$.

Write $B$ for a central width with excess $P$, $x,y$ for the two adjacent widths with excesses $p,q$, and $s=p+q$. Both pair inequalities are used at that one centre. They imply

$$(s-P)(2rP-B)\ge P\big((3t-2P)r+P-t\big),\qquad B<2rP.$$

Let $H$ count the pairs with $2(a_i+a_{i+1})<d$ for which at least one of the two exterior excesses exceeds $\lfloor(3t-1)/2\rfloor$. For each such pair take the **right** exterior centre and its two immediate neighbours. The light pairs start at least three positions apart. The chosen triples are disjoint even at the seam. Each centre has $2B>d$. [Heavy](lean/Odd/Heavy.lean) proves $s+6P\ge9t$ there. For $2P\le3t$ this uses a small table in $t,P,s$, after eliminating $r$ with $r\ge17$. Larger $P$ gives the inequality directly.

Give a site value $u_i+5a_i$. A chosen triple has value $5d+s+6P\ge5d+9t$ and an unused site has value at least 6. The total is $8A-dn$. [Packing](lean/Odd/Packing.lean) proves

$$8rtn+tH\le 8A+(5rt+t-6)(n-3H).$$

Thus $3H=n$ gives positive surplus at least $tH/8$, including arbitrarily long runs of adjacent groups. At a failure there must be $0<3H<n$ and $8+tH\le(5rt+t-6)(n-3H)$. In conjunction with the old inequality $(r+1)(rtn-A)\le rtH$, this controls both ends of the possible density range. The unoccupied positions still matter.

## Transfers in a residue class

Consider five successive widths $(Y,x,B,y,X)$ with the notation above. Then $X+P=x+q$ and $Y+P=y+p$. Put $g(z)=\min(8z,r)$. When $5B+r\ge5rt$, [StarBudget](lean/Odd/StarBudget.lean) and [StarCharge](lean/Odd/StarCharge.lean) give

$$200(s+3P-5t)+g(x)+g(y)-g(X)-g(Y)\ge8\,\mathbf 1_{2B>d}.$$

For $2P\le3t$ the first displayed pair estimate forces $s>P$. Eliminating $r$ gives the necessary inequality

$$85P(3t-2P)\le17(s-P)(10P+1-5t)+5P(t-P)_+.$$

Only $s+3P\le5t+1$ needs the finite check. The Lipschitz bound for $g$ handles most cases. When $s+3P=5t$ with $P=t$ or $P=t-1$, the widths $x,y$ are already on the constant part of $g$ and $2B\le d$. For $2P>3t$ the two exceptional configurations are treated directly. In particular $t=9$, $(p,P,q)=(1,14,1)$ gives $s+3P-5t=-1$. Both flanks satisfy $8x,8y\le r$ and each drops by 13 towards the outside. The gain $208$ pays $200$ and leaves 8.

For $n=3v$, fix one class of centres modulo three. Let $L$ count its centres with $5B+r<5rt$ and $J$ those with $2B>d$. The transfer cancels around the class and [PhaseCharge](lean/Odd/PhaseCharge.lean) proves

$$125rtn+J\le 125A+125(t-1)L.$$

In particular every class must visit a low width at a failure. A failing period also requires a light pair with $2(a_i+a_{i+1})+2<d$, so the next width satisfies $2a_{i+2}\ge d+5$. By the v6 variation bound for a class, the drop from this peak to a low width is strictly less than $v(t-1)$. For $3\nmid n$ use the orbit containing both the peak and the smaller member of the light pair. This gives the bounds used in the table

$$5rt+2r+37\le5t+10(n/3)(t-1)\quad(3\mid n),$$

$$3rt+17\le t+4n(t-1)\quad(3\nmid n).$$

## Changing classes within the period

Set $c(z)=400z+3g(z)$. Starting from index $i$ take the next $k$ centres, numbered $i+1$ through $i+k$. Their adjusted sum is

$$1000\sum_{j=1}^k(u_{i+j}-t)+c(a_{i+1})-c(a_i)-c(a_{i+k+1})+c(a_{i+k}).$$

A piece pays for itself if this is nonnegative. Its boundary terms cancel when pieces are concatenated. [Transfer](lean/Odd/Transfer.lean) and [Tiles](lean/Odd/Tiles.lean) allow a triple about any centre with $5B+r\ge5rt$, a single width satisfying $100(2B+P)+g(B)\ge100(2rt+t)+r$, or an uncovered site at cost at most $1250rt$. For a whole period with $b$ uncovered sites the result is

$$12rtn\le12A+5rtb.$$

[Restricted](lean/Odd/Restricted.lean) applies the bounds to actual distance layers from a diametral endpoint, with $A=N$ and $n=D+1$. If at most two sites are left over, $rtD\le N$. More generally a bounded number of uncovered sites suffices for the asymptotic assertion. Arbitrarily many changes of class are allowed.

For pieces of any length up to a fixed $K$ the theorem `repeated` gives $12rtnm\le12Am+5rtKb$ if $m$ copies admit a partition with $b$ exceptions. Hence `bounded` proves $A\ge rtn$ if there is a uniform bound on $b$ as $m$ grows. The next examples show why this sufficient condition cannot simply be assumed for all words.

## What breaks the local approaches

### Arbitrarily many consecutive negative groups

[Wave](lean/Odd/Wave.lean), [WaveWord](lean/Odd/WaveWord.lean) and [NegativeRun](lean/Odd/NegativeRun.lean) treat every $5\le t\le9$ and every integer $m\ge1$, at arbitrarily large ranks. Put $P=2t$, $L=P-1$, choose $r=4R$ with $R\ge1+mL$ and $r\ge17$. With $z_j=L\min(j,2m-j)$ on $0\le j\le2m$, concatenate $2m$ triples

$$\left(d+P-2-mL,\quad1+z_j,\quad1+mL-z_{j+1}\right).$$

The peak cap is $P$. Both other caps equal 1 for the first $m$ triples and $4t-1$ for the return. All $2m$ light pairs are counted. For the entire outward run, the sum of the two interior caps plus half of each exterior cap is $2+2t<3t$. Even the full three-edge charge of v6 is negative on **every** one of these groups. For interior widths $x,y$ and common peak $B$ its exact value is

$$2r^2(P+2-3t)+2r(t+2)-2(x+y)-2B/P.$$

The total mass is $6mrt+2mt$. This rules out both the fixed half-share allocation and nonnegativity on arbitrary strings of a fixed number of consecutive v6 groups. It explains the role of the return path.

### Why the boundary has to carry more information

[Seam](lean/Odd/Seam.lean) gives an obstruction for **each** rank and multiplier in the band. Put $c=\lfloor r(t-4)/(t-1)\rfloor$, $B=c(t-1)$, $x=(2r-c)(t-1)$, $y=r(t+2)-1$. The word $(d,y,x,B,y,x)$ is legal and has positive total surplus. The three middle caps at positions 2, 3, 4, starting at 0, are all $t-1$. The pairs at positions 1–2 and 4–5 are identical. Hence any real function of these two widths gives zero net transfer. This contradicts a per-triple lower bound by $t$ for **any** fixed real weighting of the three caps with positive total weight. The local triple cannot be repeated freely, since $x+y>2r(t-1)$. This is why `segment` needs the large-centre condition. A method that carries excess or slot information across a seam remains possible.

### Variable-length pieces still leave linearly many exceptions

[Barrier](lean/Odd/Barrier.lean) and [Barriers](lean/Odd/Barriers.lean) give the following examples for the specific adjusted sum above.

| $t$ | $r$ | Period $n$ | Allowed piece lengths | $A-rtn$ |
|---|---:|---:|---:|---:|
| 5 | 31 | 141 | 1–9 | 614 |
| 6 | 37 | 147 | 1–9 | 867 |
| 7 | 41 | 162 | 1–9 | 1,090 |
| 8 | 50 | 177 | 1–9 | 1,505 |
| 9 | 200 | 696 | 1–30 | 6,682 |

The input is a list of widths and a cyclic integer label $F$. Lean recomputes the excesses, verifies the exact five-width conditions, checks positive total surplus and checks every piece of length $1\le k\le K$ from every position $i$. If the piece pays for itself then $F(i+k)+k\le F(i)$. There is no way to partition any positive number of copies entirely into such pieces. More strongly $F(i)+K\le2n$. For any partition of $m$ copies with $b$ unchecked pieces we get $mn\le2nb$ by telescoping. Thus at least $\lceil m/2\rceil$ exceptions are needed even with arbitrary starting position and crossings of period boundaries. Both limits in this argument are specific to the displayed weights and length ranges. No impossibility result for unrestricted lengths or other potentials is claimed.

The offline generator [barriers.py](lean/tools/odd/barriers.py) constructs a declining and a rising width separated by small layers. It computes labels by processing sinks in the directed graph of affordable pieces. The kernel does not rely on this algorithm.

### Remaining obstacle

The three-class estimate controls stretches with a large centre. A deficit could only occur when the active class changes and the uncovered sites have sufficient loss. The block examples show a genuine difficulty in proving that only boundedly many transitions need attention. The examples themselves have excess mass. An induction or a switch estimate using *strict negative total mass* could still succeed. The first-rank reduction `refilter` preserves all v6 projection requirements. It does not establish that descent always works. Exploratory floating-point tests of monotone edge allocations and separable potentials yielded no uniform proof. No search over all pairs in the intervals or mesh refinement is used here.

## Reproduction and scope of checking

Use the pinned Lean toolchain 4.37.1. From the repository root run

```bash
cd lean
lake exe cache get
bash tools/odd/build-v7.sh
bash tools/odd/audit-v7.sh
bash tools/odd/replay-v7.sh
```

The build script runs the default `lake build` and counts repeated legacy import warnings. The audit checks the generated data against the source and calls `lake env lean OddDischargeTests.lean`. To regenerate the packed Lean file explicitly use `python3 tools/odd/barriers.py --write`. No external verifier is trusted by these Lean proofs.

* [Build](out/odd-v7/build.txt) completed 19,659 jobs using the existing dependency cache. This was an incremental build. Earlier warnings are preserved in the log.
* [Audit](out/odd-v7/audit.txt) covers all 101 named new theorems and 12 kernel examples. Only `propext`, `Classical.choice` and `Quot.sound` occurred in the transitive reports.
* [Replay](out/odd-v7/replay.txt) calls `lake env leanchecker --verbose` on the 15 new library modules, using their imported environments. The old project-wide review was not repeated.

For prior work see [v6](PART-II-V6.md) and [the original notes](lean/ODD-PROOF.md). In particular [Cambie–Jooken](https://arxiv.org/pdf/2502.08626), pp. 2–3 and Appendix B, discuss repeatable layers and finite search. [Kenta Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) provides the $K_5$ bound and a $K_7$ counterexample. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports a separate build and bridge. [Hangdi Chen and Yaojun Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) give a negative range for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, intersected here with multiples of $3r-1$. No priority or external acceptance is asserted.
