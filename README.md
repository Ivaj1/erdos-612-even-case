# Erdős Problem 612 · Diameter and minimum degree

This repository studies both parts of the [1989 conjecture, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=6) for connected graphs of fixed minimum degree exactly $d$. The additive constant may depend on $r,d$ and is uniform in the order of the graph.

* **Part (i)** has a complete explicit classification with twelve true pairs. See the table below.
* **[Part (ii)](PART-II.md)** has a proved, terminating decision procedure for every admissible pair. The explicit classification covers $2 \le r \le 12$. A global explicit classification remains open in this work.

## Part (ii) · Odd forbidden clique

For $K_{2r+1}$-free graphs, put $d=t(3r-1)$ with $r\ge 2$ and $t\ge 1$. The question is whether $D\le n/(rt)+O(1)$ as $n$ grows. [OddAsymptotic.lean](lean/OddAsymptotic.lean) proves that the answer equals the Boolean computed in [OddClassification.lean](lean/OddClassification.lean), including an explicit order threshold.

| $r$ | All true multipliers $t$ |
|---|---|
| 2 | Every positive integer |
| 3 | 1–21 |
| 4 | 1–16 |
| 5, 6 | 1–14 |
| 7 | 1–13 |
| 8, 9, 12 | 1–11 |
| 10, 11 | 1–9 and 11 |

For both $r=10$ and $r=11$, the answers at $t=9,10,11,12$ are true, false, true, false. At $t=10$ the answers for $r=9,10,11,12$ are true, false, false, true.

For every $r\ge 3$, the multipliers 1 and 2 are true and all $t\ge 419$ are false. For $r\ge 13$, some inputs require a finite search over layer states. With $S$ states and potential bound $B$, the algorithm uses at most $SB+1$ rounds. The state space can make evaluation impractical. At $r=13$ this affects $3\le t\le 113$. See the [proof guide](lean/ODD-PROOF.md) and [tables, prior work and reproduction commands](PART-II.md).

Astra Max generated the part (ii) result. Astra Medium independently reviewed the snapshot, rebuilt the Lean proofs, audited the axioms and added the asymptotic equivalence above. These are AI checks. Part (ii) has yet to receive independent human review. Priority has not been established.

## Part (i) · Even forbidden clique

Erdős, Pach, Pollack and Tuza (1989) conjectured: if a connected graph with n vertices and minimum degree d contains no K_{2r}, and (r−1)(3r+2) divides d, then its diameter is at most 2(r−1)(3r+2)/(2r²−1) · n/d + O(1).

**Theorem.** Write d = t(r−1)(3r+2). The conjecture is **false** for all r ≥ 2, t ≥ 1 except in twelve cases, and in these twelve cases it is **true**:

| r | graphs | true for d = | false for |
|---|---|---|---|
| 2 | K_4-free | 8 | 16, 24, 32, … |
| 3 | K_6-free | 22, 44 | 66, 88, … |
| 4 | K_8-free | 42, 84 | 126, 168, … |
| 5 | K_10-free | 68, 136 | 204, 272, … |
| 6, 7, 8, 9, 10 | K_{2r}-free | 100, 138, 182, 232, 288 (t = 1) | every t ≥ 2 |
| ≥ 11 | K_{2r}-free | – | every t ≥ 1 |

The constant in O(1) may depend on r and d; in the true cases the additive constant 1 is enough. It was known (Czabarka, Singgih, Székely 2021) that the conjecture is false when d is large compared with r; they left the range d ≤ 2(2r−3)(r−1)(3r+2) open.
See [PROOF.md](PROOF.md) for the part (i) argument and earlier results.

## Lean verification for both parts

The default build now proves the whole classification for part (i).
[Classification.lean](lean/Classification.lean) combines the original
negative theorem, the original certificate for d = 8, and eleven new
kernel-checked tables. The degree theorem `E612.erdos612_even_classification`
uses the unchanged predicate `EvenConjAt` and lists all twelve pairs.
`E612.erdos612_eppt_classification` includes the asymptotic threshold in
the [1989 statement, page 78](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=6).

```sh
cd lean
lake exe cache get
lake build
lake env lean Tests.lean
lake env lean OddTests.lean
```

See [verification notes](lean/VERIFICATION.md) for the reduction, the
table format, kernel replay, and optional regeneration. All proof inputs
are included in the repository.

## Part (i) review history

[Erdős Problem a Day submission 0skk0b](https://erdosproblemaday.com/submission/0skk0b)
was marked VERIFIED on 23 December 2026 for [the earlier version](https://github.com/Ivaj1/erdos-612-even-case/tree/dc1321593eb09052227e9edadd90186bea4269b0).
That review rebuilt the Lean project and independently recomputed the tables.
At that point eleven positive cases still relied on external computations.

The [part (i) update](https://github.com/Ivaj1/erdos-612-even-case/commit/4bbbb908d1b61ce1180dd8d576d0e0df20a69b62) added kernel proofs for those eleven
cases and combined both directions in Lean. The [build and audit logs](out/lean)
record local checks of the updated formalisation. The earlier review does
not cover these changes. No independent human review is claimed.

**Files**

- [PROOF.md](PROOF.md): proof, finite checks, what was known. [BLOCKS.md](BLOCKS.md): Lemmas 1 to 3 and the first tables.
- `python check_all.py` (standard library, seconds): all false cases.
- `python check_lower.py 3 1` (numpy, under a minute): the true case r = 3, d = 22, in Python.
- `lower/`, `verify/`, `second/` (Rust, no packages), `run_all.sh`; outputs in `out/`. The first eight cases take seconds to minutes; r = 9 and 10 take longer and need up to a few GB of memory.
- `lean/` uses Lean 4.37.1 and Mathlib v4.37.1. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

The original part (i) proof and formalisation were produced by Claude (Anthropic) at the request of Ivaj. The remaining positive cases and classification were formalised with Codex. Corrections are welcome in the issues.
