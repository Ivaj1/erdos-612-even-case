# Proof guide for the original part (ii)

See [the statement, results and attribution](../PART-II.md). All theorem names below are in `E612.Odd` unless qualified. Write $k=2r$, $d=t(3r-1)$, $p=rt$ and $D=\operatorname{diam}(G)$. In particular $d+t=3p$. The target is $D\le n/p+C$ for a single real constant at each fixed pair. The minimum degree is exactly $d$.

## A finite characterization valid at every rank

[States.lean](Odd/States.lean) specifies a finite test independently of any relaxation. Set

$$B=d+2pd,\qquad W=B+2p.$$

A state $a$ specifies a set of active slots among $W$ positions, a Boolean matrix defining a simple graph on the layer, and an integer $b_a(x)\in[0,d]$ per position. The graph uses the loopless symmetric part of the matrix. Only active positions matter. Write $|a|$ for their number. A step $a\to a'$ is possible if some cross adjacency matrix satisfies all of the following.

1. Both layers are nonempty.
2. For every active $x$ on the left, $b_a(x)$ plus its internal and outgoing degrees is at least $d$.
3. Every active $y$ on the right has at least one incoming edge, and at least $b_{a'}(y)$ incoming edges.
4. For any clique on each side, possibly empty, complete cross adjacency between them implies that their combined size is at most $k$.

`Pass` asks for an integer function with $0\le f(a)\le B$ satisfying

$$ f(a)+p\le |a|+f(a') $$

on every step. `classify` decides this finite proposition. There are $2^{W^2+W}(d+1)^W$ raw states, including redundant encodings. Even the state set alone can be extremely large. The theorem guarantees mathematical decidability without a practical running time for arbitrary inputs.

### A bounded algorithm

[Iteration.lean](Odd/Iteration.lean) proves the correctness of a second implementation. This is the one used by `answer`. Starting from $f_0=0$, store the updated values after each round of relaxation.

$$f_{i+1}(y)=\max\big(\{f_i(y)\}\cup\{f_i(x)+p-|x|: x\to y\}\big).$$

The update is monotone, and induction shows that any feasible potential dominates every iterate. Stop with a negative answer if any coordinate exceeds $B$, or a positive one as soon as all constraints hold. Every strict increase raises the sum by at least one. With $S$ states, after $SB+1$ rounds a bounded sequence must have stabilized. The proof identifies the stored finite sets of pairs with the mathematical functions at every round and proves that the early exits give the same verdict. This avoids enumerating $(B+1)^S$ potential functions. It still has to handle the underlying states and cross matrices. The tests include two small weighted cycles with opposite answers.

### A potential gives the bound

[Sufficiency.lean](Odd/Sufficiency.lean) uses distance layers from an endpoint of a diametral geodesic. A vertex has neighbors only in its own layer and the two adjacent layers. For every layer of size at most $W$, label its vertices and record its actual internal graph and its preceding degrees truncated at $d$. Two consecutive such layers satisfy the step condition. Condition 4 follows because the two cliques would make a clique in the original graph.

Give every larger layer the potential $B+p$. On entry from a small layer the left side is at most $B+p$. On exit from a large layer the left side is $B+2p=W$, already covered by the departing layer. Adding the inequalities gives $pD\le n+B+p$. The lemma `factor` proves the precise conversion of coefficients over the reals.

### A violation yields a repeatable graph

[Realize.lean](Odd/Realize.lean) constructs a finite graph from a word of states with specified cross matrices. A vertex is a layer index and an active slot. If the initial layer is a singleton with zero back count, the next layer has size $d$, and the terminal layer has all back counts $d$, then the minimum degree is exactly $d$. The singleton forces equality. The predecessor condition gives connectivity, and every clique lies in at most two consecutive layers. The diameter is at least the difference between the extreme indices.

A walk of $L$ steps costs the sum $A$ of the sizes of the **departing** layers. Concatenation adds costs, including when the two endpoints are identical. Use an independent layer of size $d$ with every back count $d$ as a common endpoint $H$. [Necessity.lean](Odd/Necessity.lean) repeats any walk from $H$ to $H$ an arbitrary number $m$ of times. Prefix a singleton and an independent layer of size $d$ with zero back counts and use complete cross edges at each of these two joins. The resulting graph has at most $mA+2d+1$ vertices and diameter at least $mL$. Thus $A<pL$ contradicts any fixed additive constant.

Conversely, suppose every such closed walk has $pL\le A$. An arbitrary walk then satisfies $pL\le A+B$. To see this, remove any first or last charged layer of size at least $p$, using induction on length. Each removal only increases the gain $pL-A$. If the two remaining boundary layers are small, [Caps.lean](Odd/Caps.lean) joins each to $H$ through an independent layer providing $d$ private neighbors per boundary vertex. Each new vertex meets just one boundary vertex and every vertex of $H$. This is safe for cliques and gives the required incoming counts. Replace the final outgoing edge and add the bridges. The resulting walk is three steps longer and costs at most $A+d+2pd$. This proves the asserted bound.

For each state take the largest nonnegative gain of a walk ending there. Zero is attained by an empty walk, and all candidates lie in $[0,B]$. Appending one step proves the potential inequality. [Core.lean](Odd/Core.lean) combines the directions in `classification` and `cycle_iff`. These arguments establish necessity as well as sufficiency. Simpler tables used for individual true cases only require sufficiency.

### Every true case is sharp at finite orders

[Exact.lean](Odd/Exact.lean) applies the same bounded-gain argument at any width at least $pd$. Repetition rules out a profitable loop from any state to itself. Take width $n+pd$, encode the whole BFS word and add a step from its last layer to a new copy of its first layer. A single edge suffices. Every vertex of the last layer already has its full degree, the root requires only one incoming edge, and the crossing edge cannot create a clique of size three. This loop has length $D+1$ and cost $n$. Consequently every true case satisfies

$$p(D+1)\le n.$$

The reverse implication is immediate. [OddClassification.lean](OddClassification.lean) packages the equivalence in `sharp_iff`.

## Positive certificates

Kitamura's stronger result proves every case at $r=2$. The remaining positive proofs use the generic BFS lemmas of [E612full.lean](E612full.lean). For successive layer sizes $b,c,e,f$ put $u=b+c+e-d$, $w=c+e+f-d$. Let $s,v$ be the clique sizes used in the layers of sizes $c,e$. The inequalities `E612.Table.excess` and `E612.Table.joint` from [Layer/Bound.lean](Layer/Bound.lean) give

$$1\le u,\quad c\le su,\quad 1\le w,\quad e\le vw,$$

$$c+e+s(w-u)_++v(u-w)_+\le k\max(u,w).$$

Here $x_+=\max(0,x)$. For each triple the excess $u$ must pay $t$ on average, since $d+t=3p$. A bounded nonnegative potential $q$ with

$$q(c,e,u)+t\le q(e,f,w)+w$$

and the initial estimate $t\le q(c,e,u)+u$ controls the sum of the deficits $t-u$. The sum of the triple sizes counts interior layers three times, with explicit endpoint corrections in `triple_sum`. For the tables the proof uses twice these costs.

[Small.lean](Odd/Small.lean) handles $t=1,2$ at every rank. At $t=1$ take zero. For $t=2$ the potential is as follows.

| Excess | Potential |
|---|---|
| $u=1$ | 2 if $2k\le e+1$, otherwise 1 |
| $u=2$ | 1 if $4k\le c+2e$, otherwise 0 |
| $u=3$ | 1 if $2k\le c+1$ and $6k+3\le 2c+3e$, otherwise 0 |
| $u\ge4$ | 0 |

A large incoming excess resets the potential, and a large outgoing excess pays for any previous deficit. In the nine remaining cases, substituting $c+e+f+2=3k+w$ reduces the step to integer linear arithmetic.

For $t>2$, [Check.lean](Odd/Check.lean), [Sound.lean](Odd/Sound.lean) and [Bound.lean](Odd/Bound.lean) adapt the packed comparison method from part (i). This application has $h=2t$, $2d+h=3(2p)$ and maximum cost $M=2(U+1)-h$. Store excesses $1,\ldots,U$. If $w>U$, then $2w\ge M+h$, so a reset is valid. The proof also checks transitions from a reset, including the initial step. A stored hint for each positive coordinate is proved to be a lower bound on the required clique size. Using smaller values in the joint inequality can only add transitions to be checked.

The three cyclic coordinates $c,e,d+U-c-e$ sum to $d+U$. For a step of excess $w$, the pair changes from $(c,e)$ to $(e,d+w-c-e)$. By rotating the phase the checker can align the two grids with a single shift. [Layer/Words.lean](Layer/Words.lean) proves the correctness of comparisons on digits of width 24 bits. The [loader](Odd/Load.lean) doubles the encoded costs to recover the integer table and builds natural number literals. Its output still has to pass all grid, cost, hint and step checks. Each row proof in `Odd/Data*.lean` is by `decide +kernel`. No result from the C++ search or Python generator is a hypothesis. The theorem `via_table` checks the exact parameters of each application.

## How to construct the counterexamples

[Blocks.lean](Odd/Blocks.lean) uses two graph constructors proved in [E612full.lean](E612full.lean). Let $L$ be the length of a period, $A$ its total number of vertices and $g=pL-A$ its gain. For every positive integer $m$, the graph with $m$ copies and two end layers has

$$\delta(G)=d,\qquad D\ge mL+1,\qquad n\le mA+4d.$$

Thus $pD-n\ge mg+p-4d$ grows without bound for any $g>0$. Both constructions keep the graph connected, forbid $K_{k+1}$ and verify the boundary conditions as well as the cyclic interior conditions.

### Colored periods

For an explicit example run `python3 tools/odd/witness.py 10 10`. The JSON array `weights` contains $L$ rows, each giving the sizes of the $k$ color classes of the layer. Use $m$ copies in a line. Prepend and append a row with $d$ vertices each of colors 0 and 1, all other entries zero. Distinct vertices are adjacent precisely when their layer indices differ by at most one and their colors differ. The copies form a chain, with no edge from the final copy back to the first. A vertex of color $z$ in an interior row $i$ has degree

$$\sum_{j=i-1}^{i+1} (|A_j|-A_{j,z}).$$

Every occupied cell must reach $d$ and at least one internal cell attains $d$. The formal `CRow` test checks this equality away from the end layers, a suitable predecessor of every occupied cell, and the colors at the joins. For $r=10,t=10$, the period has 101 layers and 10,099 vertices. Here $p=100$, so each copy adds one to the gain.

The optional [graph expander](tools/odd/expand.py) realizes each nonempty color class by a range of consecutive vertex IDs, with an edge between two IDs exactly as prescribed above. Its distances are measured from the first vertex. One row of the [sample runs](../out/odd/graphs.txt) uses three repetitions at $r=3,t=22$.

The search for candidate periods used predecessor cycles of the relaxed layer inequalities and integer optimization on fixed color supports. Search failures carry no mathematical conclusion. The explicit data suffice for reproduction. In `K*Negative.lean`, a residue class of multipliers $b+mh$ uses a base matrix $B$ plus $m$ times a matrix $T$. The support of $T$ is contained in that of $B$. The increment inequalities are checked on **all** occupied cells of $B$, including those with zero increment. There is a common tight cell. The base has strictly positive gain and the increment has nonnegative gain. The theorem `progression` proves the result for every $m\ge0$. Here $m$ is the progression index and is independent of the number of repetitions in the graph. Individual periods fill gaps below the starts of the progressions. [Quick.lean](Odd/Quick.lean) provides direct recursions with proofs of the same conditions for the largest blocks.

### Multipartite periods with variable rank

The second graph constructor splits a layer of size $A_i$ as evenly as possible into at most $G_i$ independent classes. It joins distinct classes in the layer and adds every edge between consecutive layers. At most $G_i+G_{i+1}\le k$ vertices of a clique can occur in an adjacent pair. A class size bound $Q_i$ is sufficient if

$$0<Q_i\le A_i\le G_i Q_i,\qquad d+Q_i\le A_{i-1}+A_i+A_{i+1}.$$

[Triples.lean](Odd/Triples.lean) and [Arc.lean](Odd/Arc.lean) check the cyclic joins and the extra conditions for the caps. Add a complete bipartite layer with two parts of size $d-A_0$ at the start and two parts of size $d$ at the end. Each vertex in the first cap has degree exactly $d$. The JSON `layers` field lists $(A_i,G_i)$ for these periods before capping.

**Variable closing layers.** The construction in [Arc.lean](Odd/Arc.lean) adapts the even-$k$ chain in Section 2 of [Chen and Chen](https://arxiv.org/html/2609.03346v1). Put $\tau=2r-1$, $m=\tau-2$, $Z_j=\lfloor(j+1)d/\tau\rfloor$, $b=Z_0$, $a=d-Z_m=\lceil d/\tau\rceil$, $s=t+\tau$. For $0\le j<m$ use the following triples.

| Quantity | Ordinary triple | Four final layers |
|---|---|---|
| $A$ | $1,d-Z_j,Z_{j+1}$ | $1,a,d-s,b$ |
| $G$ | $1,m+1-j,j+2$ | $1,g,k-g,g$ |
| $Q$ | $1,b+1,b+1$ | $1,b+1-s,a+b-s,b+1-s$ |

[Large.lean](Odd/Large.lean) proves that for $r\ge4$ it suffices to have

$$1\le g\le k-2,\quad s\le b,\quad a\le g(b+1-s),\quad d-s\le(k-g)(a+b-s).$$

The sum telescopes to $(m+2)d+m+1-s=p(3m+4)-1$. The parameter $g$ lets the two shoulders use more classes when necessary. [Threshold.lean](Odd/Threshold.lean) and [Large.lean](Odd/Large.lean) give sufficient bounds with $g=3,4,9,15$. The predicate `closing` tries the smallest feasible $g$ for the shoulders.

**Two stretches of triples.** [Uniform.lean](Odd/Uniform.lean) gives a different way to obtain a period of length $3(N+M)+1$. Write $Z=6aN$ and $x=Z+jh$. Use the following rows followed by a singleton with $G=Q=1$.

| Quantity | First $N$ triples, $0\le i<N$ | Next $M$ triples, $0\le j<M$ |
|---|---|---|
| $A$ | $6a(N-i),d+2a-Z,6a(i+1)$ | $1,d-x,x+h$ |
| $G$ | $3N,k-3N,3N$ | $1,\lceil(d-x)/(h+1)\rceil,\lceil(x+h)/(h+1)\rceil$ |
| $Q$ | $2a,8a,2a$ | $1,h+1,h+1$ |

The predicate `Fits` verifies the bounds needed throughout, including where the stretches meet. The total size is $N(d+8a)+M(d+h+1)+1$. The remaining strict inequality is

$$8aN+(h+1)M+1<(N+M)t+rt.$$

For example, [Optimized.lean](Odd/Optimized.lean) chooses

$$N=\lfloor r/9\rfloor,\quad a=\lceil 3t/14\rceil,\quad h=\lfloor d/(2r-2)\rfloor,\quad M=\lceil(d-2Z)/h\rceil.$$

At $r\ge180,t\ge153$ the estimates give $M\le 2r-2$, $2Mh\le 3Mt+4t$ and $Mh+2Z<d+h$. Combining them with $14a\le3t+13$ and $r\le9N+8$ makes $35t+456N+315\le3Nt$ sufficient. This proves the regions $r\ge180,t\ge419$ and $r\ge17010,t\ge153$. [Tail.lean](Odd/Tail.lean) contains an earlier choice $N=\lfloor r/18\rfloor$ and $a=\lceil t/5\rceil$.

**Closing the finite interval.** For $9\le r<180$ use the analytic upper endpoints

| Ranks | First multiplier guaranteed by the closing layers |
|---|---|
| 9–38 | $12(2r-1)$ |
| 39–109 | $3(2r-1)$ |
| 110–179 | $\lceil5(2r-1)/2\rceil$ |

[Window.lean](Odd/Window.lean) tests every $419\le t$ below that rank's endpoint, 30,768 pairs in total. It tries the closing layers and a short list of integer choices for the two stretches. Each success entails a counterexample by `test_false`. The bounded Boolean recursion is checked by the kernel and its elimination lemma retrieves any specified entry. This covers the finite interval without making an assumption about larger ranks. The explicit small-rank results finish the proof of `uniform_false`.

## Verification scope

The [tests](OddTests.lean) check the statement with the printed single fraction, check examples across the changes of truth value and exercise individual link conditions. The [logs](../out/odd) record the build, the axiom audit, the optional regeneration and the kernel replays. Lake may print linter warnings, including legacy Mathlib import warnings in the reused graph developments. The checker replays each new library module relative to its compiled dependencies. The original project, Mathlib and the Lean runtime are the pinned imports. Python and C++ are optional tools for reproducing the supplied witnesses. A failure of a search or a quick arithmetic test is never used to infer a positive answer.
