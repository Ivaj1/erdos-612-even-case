# Erdős 612(ii) · checking the last 333 ranks

> **Historical v29 record.** The [v30 joint proof and audit](PART-II-V30.md) supersede all pending integration statements below. See the [tested entry point](PART-II-V30.md#reproduction) and [public release](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v30).

## Scope and status

Lean 4.37.1 accepted the graph theorem [`E612.Odd.Keel.completed`](lean/Odd/KeelProof.lean). This is precisely the right-hand side of [`E612.Odd.Fan.exact_reduction`](lean/Odd/FanFinish.lean) from [v28](PART-II-V28.md). The last 333 pairs are all positive. The source of the unconditional theorem [`E612.Odd.Keel.original`](lean/Odd/KeelFinish.lean) uses those two theorems by modus ponens. The public base for reconstructing this snapshot is [a4310f4](https://github.com/Ivaj1/erdos-612-even-case/commit/a4310f4e8b5a209ae6aafdbbe091818156447e54), followed by the verified additions from private v28 (`5b54d9cdf003e3c4e81c28d6308b4afb6de5196d`).

**Integration status.** The two inputs to that last inference were kernel checked in separate runs. The original cloud workspace with the historical compilation products became inaccessible. The recovery build checked all 333 graph cases from source without importing the historical catalog. It did not load `Odd.FanFinish` and `Odd.KeelProof` in one Lean process. The global file and its transitive `#print axioms` are therefore still to be run in the regular Lake build. The historical [v28 audit](out/odd-v28/audit.txt) and [v29 audit](out/odd-v29/axioms.txt) report only subsets of `propext`, `Classical.choice`, `Quot.sound`. The [interface test](out/odd-v29/interface.txt) checks the last composition as a function of the earlier theorem.

| Multiplier | New inclusive ranks | Streams | Pairs |
|---|---|---:|---:|
| 9 | 42–80 | 39 | 39 |
| 9 | 117–192 | 51 | 76 |
| 9 | 238–455 | 53 | 218 |

The 453 stream covers through 458. Only 453–455 count as new. All earlier conclusions and inputs are preserved. [The table](out/odd-v29/intervals.csv) counts the 6,906,875 entries in the finite v10 inventory, of which 6,906,542 already had Lean proofs. Coverage is now 6,906,875 with Lean proofs, zero external-only and zero unknown. This counts individual pairs from the proved intervals and keeps the existing truth plane. It does not count the exceptional pairs or the infinite families outside the inventory.

## Statement

For integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$, let $D(r,d)$ mean that some $C\in\mathbb R$ and $N\in\mathbb N$ work for **every** finite connected simple graph of order $n\ge N$ with no $K_{2r+1}$ and with minimum degree **equal to** $d$, so that
$$
\operatorname{diam}(G)\le \frac{3r-1}{rd}\, n+C .
$$
Both quantifiers precede the graph. The lemma [`eventual_iff`](lean/Odd/Eventual.lean) recovers this form from the all-orders claim. In the converse direction one increases the constant to cover small graphs. The v18 disjunction equivalent to $D(r,d)$ is
$$
r=2\ \lor\ t\le9\ \lor\
(t=10\land(r\le9\lor r=12))\ \lor\ (t=11\land r\le15)\ \lor\
(r\le7\land t\le13)\ \lor\ (r\le6\land t\le14)\ \lor\
(r\le4\land t\le16)\ \lor\ (r\le3\land t\le21).
$$
For example, $r=10$ gives false at $t=10$ and true at $t=11$. No change to part (i) is needed.

## What Lean checks

* [KeelCycle](lean/Odd/KeelCycle.lean) retains both palette witnesses at the two relevant edges of a realizable word. A witness $m$ for consecutive layer sizes $x,y$ and widths $p,q$ satisfies $m\le2r$, $x\le mp$ and $x+y\le mp+(2r-m)q$. The symmetric condition holds at $z,y$ for $w,q$. These are necessary conditions derived from the word rules.
* For $p\le q$, write $a=r$, $x+y+z=9(3a-1)+q$. Then $z+2aq+9\ge (q-p)m+27a+q$. For **any** trial integer $s$, either $s>m$ and $sp\ge x+p$, or $s\le m$ and $z+2aq+9\ge(q-p)s+27a+q$. When $q<p$ the filter accepts unconditionally. This proves soundness of the two bit masks even if the reciprocal calculation guesses poorly. See `useContact` and `contactFlag` in [KeelTransfer](lean/Odd/KeelTransfer.lean). A bit parallel comparison is justified with lane bounds, including the two offsets and the cut to 2047. The search cannot exclude an actual graph transition by a rounding error.
* For $42\le r\le80$ the endpoint reserve is $r(r+1)\max(0,\ell-13)/3$, where $\ell$ is the reach of the pair. The larger allowance at the endpoints is coupled with slope bounds of 51, 43 and 23 per hundred. [KeelEnd](lean/Odd/KeelEnd.lean) splits the maximum of the two widths at 14 and 128. Between them, [KeelBoxes](lean/Odd/KeelBoxes.lean) supplies two trees with 544 and 1,583 leaves. The proof splits integer widths without gaps and uses closed overlapping intervals for normalized rational gaps, scaled by 4096. The logical implication for each leaf, the change of scale and endpoint inequality are proved in Lean. There is no discretization assumption on a rational gap.
* For 117–192 and the higher ranks, [KeelBridge](lean/Odd/KeelBridge.lean) identifies the executable predicates with the existing Rime and Wide proof interfaces by definitional equality. The last 104 streams are the v28 candidates. Pages, caps, axes and transition slices are checked in bounded pieces using kernel reduction. Individual long strips can be split again by `singleton`. `join` and the slice concatenation lemmas prove coverage. [KeelLowBridge](lean/Odd/KeelLowBridge.lean) supplies the corresponding result with the stronger contact filter.
* Binary readers produce Lean data terms. A native witness generator or a changed input has to pass all the kernel checks. Logs and hashes serve reproducibility only. No generated oracle or additional axiom is used in the proof.

## Reproduction

[Reproduction instructions](REPRODUCE-V29.md) give both the integrated build and an independent check of the new graph theorems. [Machine-readable evidence](out/odd-v29/catalog.json) and the [input manifest](lean/tools/odd/keel/binary-inputs.csv) record the exact coverage and inputs.

## Attribution

See [v28](PART-II-V28.md) for prior proofs and attribution, including [Kitamura](https://github.com/KitaKen1/erdos-612-lean) on $K_5$, [Cambie–Jooken](https://arxiv.org/abs/2502.08626) on repeatable layers and finite search, and [Chen–Chen](https://arxiv.org/abs/2609.03346) on large-degree counterexamples. [ToskElCalcetin, UDG4PB](https://erdosproblemaday.com/submission/udg4pb) cites Ivaj's twelve pairs from part (i) and gives a related uniform estimate under a minimum-degree lower bound. [32W5A4](https://erdosproblemaday.com/submission/32w5a4) and [RT6FPU](https://erdosproblemaday.com/submission/rt6fpu) concern part (i) and part (ii) v3 respectively. Neither review applies to this version.
