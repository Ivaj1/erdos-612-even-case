# Erdős #612, original part (ii)

**Historical report.** See [part (ii), fourth report](PART-II-V4.md) for current explicit results and the reduced inventory.

The part (ii) snapshot builds on [4bbbb908](https://github.com/Ivaj1/erdos-612-even-case/commit/4bbbb908d1b61ce1180dd8d576d0e0df20a69b62). Nothing in the mathematics of part (i) is changed. Astra Max generated the results and Astra Medium independently verified the snapshot in a separate environment. Human review and confirmation of priority remain outstanding. The archived logs cover the snapshot before the additional [asymptotic bridge](lean/OddAsymptotic.lean).

## What the theorems say

Fix integers $r\ge2$ and $t\ge1$, write $d=t(3r-1)$ and $p=rt$. The [1989 paper by Erdős, Pach, Pollack and Tuza](https://users.renyi.hu/~p_erdos/1989-28.pdf), pp. 78–79, asks whether connected $K_{2r+1}$-free graphs of order $n$ and **exact** minimum degree $d$ satisfy

$$D\le\frac{3r-1}{rd}n+O(1)=\frac{n}{p}+O(1).$$

The constant is uniform over all such graphs at fixed $r,d$. The default build includes `referee_asymptotic`, which proves the equivalent statement with an explicit order threshold. For smaller orders the diameter is bounded by the order. The Lean statement [Claim](lean/Odd/States.lean) uses a real constant and the product of $(3r-1)/r$ with $n/d$. The theorem [original](lean/OddClassification.lean) uses the single fraction as printed on p. 79. [OddTests.lean](lean/OddTests.lean) checks this statement and concrete transitions. The amended conjecture, where the degree assumption is a lower bound, is outside this work.

**Exact criterion for every pair.** [eppt_ii](lean/OddClassification.lean) proves that the answer at admissible $r,d$ is the Boolean `E612.Odd.answer r (d/(3*r-1))`. Its fallback [relax](lean/Odd/Iteration.lean) iterates over a finite graph of layer states. The correctness proof includes a termination bound and early stopping. [cycle_iff](lean/Odd/Core.lean) gives the dual characterization by a strictly profitable closed walk. [sharp_iff](lean/OddClassification.lean) proves a strengthening common to every true case. The exact inequality $p(D+1)\le n$ holds at every order. For each $r\ge3$, `rank_list` proves that `trueMultipliers r` gives exactly the full set of true multipliers in a list contained in $1,\ldots,418$. Computing the entire list is impractical when it reaches the general fallback.

**Explicit evaluations.** The following rows have no gaps. The periods in the last two columns are examples at the first false multiplier.

| $r$ | Forbidden clique | True multipliers | False multipliers | Last true $d$ | First false $d$ | Layers per period | Vertices per period |
|---:|:---:|:---|:---|---:|---:|---:|---:|
| 2 | $K_5$ | all | none | — | — | — | — |
| 3 | $K_{7}$ | 1–21 | ≥22 | 168 | 176 | 29 | 1,913 |
| 4 | $K_{9}$ | 1–16 | ≥17 | 176 | 187 | 165 | 11,219 |
| 5 | $K_{11}$ | 1–14 | ≥15 | 196 | 210 | 25 | 1,874 |
| 6 | $K_{13}$ | 1–14 | ≥15 | 238 | 255 | 59 | 5,309 |
| 7 | $K_{15}$ | 1–13 | ≥14 | 260 | 280 | 133 | 13,033 |
| 8 | $K_{17}$ | 1–11 | ≥12 | 253 | 276 | 145 | 13,919 |
| 9 | $K_{19}$ | 1–11 | ≥12 | 286 | 312 | 86 | 9,287 |
| 10 | $K_{21}$ | 1–9, 11 | 10, ≥12 | 319 | 290 | 101 | 10,099 |
| 11 | $K_{23}$ | 1–9, 11 | 10, ≥12 | 352 | 320 | 217 | 23,869 |
| 12 | $K_{25}$ | 1–11 | ≥12 | 385 | 420 | 244 | 35,132 |

**The truth values are nonmonotone in both parameters.** At $r=10$ the degrees $261,290,319,348$ give true, false, true, false. At $r=11$ the degrees $288,320,352,384$ do the same. With $t=10$ fixed, the answers at $r=9,10,11,12$ are true, false, false, true. The theorem `switches` records all these evaluations. In particular, the first false degree can be smaller than the last true degree.

For **every** $r\ge2$, the multipliers 1 and 2 are true. For **every** $r\ge3$, all $t\ge419$ are false. This gives an upper bound on the least uniform cutoff, while the true case $(3,21)$ gives a lower bound of 22.

The following sufficient conditions for falsity overlap. Each row gives a separate implication.

| Ranks | Sufficient condition | Lean result |
|---|---|---|
| $r\ge4$ | $t\ge3(2r-1)^2$ | `Arc.three` |
| $r\ge6$ | $t\ge12(2r-1)$ | `Arc.four` |
| $r\ge39$ | $t\ge3(2r-1)$ | `wider` |
| $r\ge110$ | $2t\ge5(2r-1)$ | `broad` |
| $r\ge180$ | $t\ge153$ and $35t+456N+315\le3Nt$, $N=\lfloor r/9\rfloor$ | `Uniform.tail9` |
| $r\ge17010$ | $t\ge153$ | `Uniform.asymptotic` |
| $r\ge3$ | $t\ge419$ | `uniform_false` |

**Remaining explicit evaluations.** For $r\ge13$ the exact inventory of inputs referred to the expensive general criterion is $3\le t<419$ where `high r t` is false and `test r t = false`. These tests use elementary integer arithmetic in [OddClassification.lean](lean/OddClassification.lean), [Window.lean](lean/Odd/Window.lean) and [Trial.lean](lean/Odd/Trial.lean). For $r\ge17010$ this leaves only $3\le t\le152$ before the arithmetic tests. For example, the inputs left at $r=13$ are $3\le t\le113$. The Lean function `inventory` and its theorem `mem_inventory` specify the remaining set for each rank. The Python utility lists it with `--inventory` and gives `unevaluated` for such inputs. The fallback is mathematically finite but prohibitively large in general. This work does not provide a simple list or threshold law for that entire region. No monotonicity in either parameter is assumed.

## Prior results and scope

* [Cambie and Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) use repeatable layers and finite searches for graphs of clique number or chromatic number at most three. This is an important precedent for the state approach. They also give the part (i) counterexample at $r=2,d=16$. [Czabarka, Singgih and Székely, Theorem 6](https://arxiv.org/pdf/2009.02611) had already disproved part (i) for sufficiently large degrees. See [the even case](PROOF.md).

* [Kenta Kitamura, commit 66060d98](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) proves the stronger $K_5$ estimate $2d(D+1)+4\le5n$ for arbitrary minimum degree. [Kitamura.lean](lean/Odd/Kitamura.lean) retains the relevant proof and BFS lemmas from the standalone source, under [Apache 2.0](lean/Odd/LICENSE-Kitamura). The [Formal Conjectures PR](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports separate checks and a bridge. It was open when checked. It is not a review of this work.
* Kitamura's [original $K_7$ example](https://github.com/KitaKen1/erdos-612-lean/blob/66060d98c780b7c75624a3fd613fab4735803d9b/lean/K7Counterexample/Results.lean) has $d=800$, $t=100$, period 71. The blocks here are independent witnesses covering all $t\ge22$ for this rank. The negative verdict at $t=100$ was already known.
* [Hangdi Chen and Yaojun Chen, arXiv:2609.03346v1](https://arxiv.org/html/2609.03346v1), Section 2, give counterexamples for even $k=2r\ge8$ and degree at least $6(6r-5)(2r-1)(3r-1)$. Intersecting with the original divisibility condition gives $t\ge6(6r-5)(2r-1)$. The variable number of classes in [Arc.lean](lean/Odd/Arc.lean) adapts their construction. The uniform construction uses a different initial stretch and the layered graph machinery from this repository.
* The general assertion in part (ii) was therefore already refuted. The fixed-degree decision theorem, the explicit transitions, and the improvements in the sufficient degree bounds are the subject of this work. Neither an external acceptance nor a resolution of the entire problem in all its formulations is claimed.

## Inspecting a pair

The optional [Spanish explorer](lean/tools/odd/explorar.html) works offline and marks inputs that need the general criterion. It uses integer arithmetic for the explicit tests. Its regression test requires Node.js and can be run from `lean/` with `python3 tools/odd/check_explorer.py`. The explorer has no role in the proof.

## Reproduction

The toolchain and Mathlib are pinned to v4.37.1. From the repository root run

```sh
cd lean
lake exe cache get
lake build
lake env lean OddTests.lean
python3 tools/odd/tables.py --check
python3 tools/odd/witness.py --audit
python3 tools/odd/witness.py 3 22 --summary
python3 tools/odd/witness.py 3 22
python3 tools/odd/witness.py 10 10 --summary
python3 tools/odd/witness.py 13 3 --summary
python3 tools/odd/witness.py 13 --inventory
python3 tools/odd/expand.py 3 22 1
```

For a known negative input, `witness.py r t` prints the full period. Use `--summary` for very large ranks to avoid allocating the entire list of layers. For small examples, `expand.py r t m` constructs the capped graph with $m$ repetitions, traverses its adjacency lists and reports the minimum degree and a diameter lower bound. Append `--edges new-file.txt` to export the edge list. Even a single period can contain millions of edges. The bound for arbitrarily many repetitions is proved in Lean.

The Lean build uses the checked-in data. The 111 positive tables, 161 arithmetic progressions, and 151 individual colored blocks are verified in Lean. Regeneration needs Python 3.10+ and a C++17 compiler. The optional witness inspector only needs Python. Use `bash tools/odd/replay.sh` for a second kernel check against the imports. The packed certificates involve large numerals, so a cold build and a replay can each take tens of minutes. The cloud workstation had four CPU cores available and a 16 GiB memory limit. On smaller hosts, `bash tools/odd/build.sh` builds the large modules in stages before running the default targets and tests. Logs are in [out/odd](out/odd). The [proof notes](lean/ODD-PROOF.md) explain the finite reduction and the constructions.
