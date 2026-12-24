# Erdős Problem 612, part (i): decided for every r and every admissible degree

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
This settles part (i) of the problem. Part (ii), on K_{2r+1}-free graphs, is not treated here; see H. Chen and Y. Chen (arXiv:2609.03346) and K. Kitamura (github.com/KitaKen1/erdos-612-lean).

## Lean verification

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
```

See [verification notes](lean/VERIFICATION.md) for the reduction, the
table format, kernel replay, and optional regeneration. All proof inputs
are included in the repository.

## Review status

[Erdős Problem a Day submission 0skk0b](https://erdosproblemaday.com/submission/0skk0b)
was marked VERIFIED on 23 December 2026 for [the earlier version](https://github.com/Ivaj1/erdos-612-even-case/tree/dc1321593eb09052227e9edadd90186bea4269b0).
That review rebuilt the Lean project and independently recomputed the tables.
At that point eleven positive cases still relied on external computations.

This update concerns part (i) only. It adds kernel proofs for those eleven
cases and combines both directions in Lean. The [build and audit logs](out/lean)
record local checks of the updated formalisation. The earlier review does
not cover these changes. No independent human review is claimed.

**Files**

- [PROOF.md](PROOF.md): proof, finite checks, what was known. [BLOCKS.md](BLOCKS.md): Lemmas 1 to 3 and the first tables.
- `python check_all.py` (standard library, seconds): all false cases.
- `python check_lower.py 3 1` (numpy, under a minute): the true case r = 3, d = 22, in Python.
- `lower/`, `verify/`, `second/` (Rust, no packages), `run_all.sh`; outputs in `out/`. The first eight cases take seconds to minutes; r = 9 and 10 take longer and need up to a few GB of memory.
- `lean/` uses Lean 4.37.1 and Mathlib v4.37.1. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

The original proof and formalisation were produced by Claude (Anthropic) at the request of Ivaj. The remaining positive cases and classification were formalised with Codex. Corrections are welcome in the issues.
