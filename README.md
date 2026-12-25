# Erdős Problem 612 · Diameter and minimum degree

This repository studies both parts of the [1989 conjecture, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=6) for connected graphs of fixed minimum degree exactly $d$. The additive constant may depend on $r,d$ and is uniform in the order of the graph.

* **Part (i)** has a complete explicit classification with twelve true pairs. See the table below.
* **[Part (ii)](PART-II-V4.md)** has an exact decision procedure for every admissible pair. For every $r \ge 37\,475\,205$, the bound holds exactly for multipliers 1 through 9. The global explicit classification remains incomplete.

## Part (ii) · Odd forbidden clique

For $K_{2r+1}$-free graphs, put $d=t(3r-1)$ with $r\ge 2$ and $t\ge 1$. The question is whether $D\le n/(rt)+O(1)$ as $n$ grows. [OddAsymptotic.lean](lean/OddAsymptotic.lean) proves that the answer equals the Boolean computed in [OddClassification.lean](lean/OddClassification.lean), including an explicit order threshold.

### Classification for sufficiently large ranks

[OddReduced.lean](lean/OddReduced.lean) proves the result in the original degree notation. For each fixed $r \ge 37\,475\,205$ and $d>1$ divisible by $3r-1$, the conjectured bound holds as $n$ grows if and only if $d\le 9(3r-1)$. See `E612.Odd.Reduced.large_asymptotic`. The order threshold and additive constant may depend on $r,d$. The rank threshold is sufficient and may be far from optimal.

| Multiplier | Sufficient rank for a positive answer | Lean theorem |
|---|---:|---|
| 6 | 380 | `sixth` |
| 7 | 3,262 | `seventh` |
| 8 | 1,799,402 | `Pulse.eight` |
| 9 | 37,475,205 | `Pulse.nine` |

Each row proves $rt(D+1)\le n$ throughout its range. The preceding rank in each row is pending. [Bands.lean](lean/Odd/Bands.lean) proves failure for all $r\ge13,t\ge14$ and for all $r\ge53,t\ge10$. For example, at $t=10$ the answers for ranks 51, 52 and 53 are false, pending and false.

### Explicit classification through rank 12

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

### What remains to be evaluated

The [first report](PART-II.md) proves termination for every pair. With $S$ layer states and potential bound $B$, the relaxation uses at most $SB+1$ rounds. The state space can make evaluation impractical. The [second report](PART-II-V2.md) extends the explicit ranges. The [third report](PART-II-V3.md) reduces the remaining inputs to a finite set. The [fourth report](PART-II-V4.md) improves both large-rank thresholds and supplies periodic counterexamples for 45,020 additional pairs.

The [current inventory](lean/tools/odd/reduced.csv) has **39,278,801 pending pairs** in 18 rows including the final empty range. Lean proves the count in `E612.Odd.Reduced.pending_count`. For $r\ge13$ outside this inventory the bound holds exactly when $t\le9$. At $r=13$ the pending multipliers are 10 through 13. The [Spanish calculator](lean/tools/odd/explorar-v4.html) runs offline after download. The Lean command below prints `unevaluated` when the explicit tests leave a pair pending. The full procedure `Reduced.resolve` decides every admissible pair in principle.

Earlier work includes [Czabarka, Singgih and Székely](https://arxiv.org/abs/2009.02611), [Cambie and Jooken](https://arxiv.org/abs/2502.08626) on repeatable layers, [Kitamura](https://github.com/KitaKen1/erdos-612-lean) on the $K_5$ bound and a $K_7$ counterexample, and [Chen and Chen](https://arxiv.org/abs/2609.03346) on large-degree counterexamples. The general conjecture had already been refuted.

Astra Max generated the part (ii) results and reports an incremental Lean build, kernel replay of 163 new v4 modules, 44 axiom reports and 48 examples. Astra Medium reviewed the original release, contributed the [asymptotic bridge](lean/OddAsymptotic.lean) and independently reproduced the v3 and v4 builds, kernel replays and inventory checks using cached dependencies. See the separate records for [v3](REVIEW-V3.md) and [v4](PART-II-V4.md#recorded-checks). These are AI checks. Independent human review and priority remain unconfirmed.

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
bash tools/odd/build-v4.sh
lake env lean Tests.lean
lake env lean OddTests.lean
lake env lean OddFurtherTests.lean
lake env lean OddInfiniteTests.lean
lake env lean OddReducedTests.lean
lake env lean --run ExportReduced.lean 37475205 9
lake env lean --run ExportReduced.lean 37475205 10
```

The staged script ends with `lake build`. The example commands return `true` and `false`, respectively. Allow several hours for a cold build and replay. See [reproduction instructions](PART-II-V4.md#reproduction) for certificate regeneration and kernel checks.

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
