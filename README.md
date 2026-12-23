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

**What each half rests on**

- *False cases:* complete Lean 4 proof, `erdos612_even_false_all` in `lean/E612full.lean`.
- *True cases:* r = 2, d = 8 completely in Lean (`even_two_eight`). For the other eleven, Lean proves that a finite table implies the bound (`even_of_pot`); the tables were computed and checked outside Lean by two programs that share no code. A sceptical reader should rerun them.

**Files**

- [PROOF.md](PROOF.md): proof, finite checks, what was known. [BLOCKS.md](BLOCKS.md): Lemmas 1 to 3 and the first tables.
- `python check_all.py` (standard library, seconds): all false cases.
- `python check_lower.py 3 1` (numpy, under a minute): the true case r = 3, d = 22, in Python.
- `lower/`, `verify/`, `second/` (Rust, no packages), `run_all.sh`; outputs in `out/`. The first eight cases take seconds to minutes; r = 9 and 10 take longer and need up to a few GB of memory.
- `lean/`: Lean 4.37.1, Mathlib v4.37.1: `cd lean`, `lake exe cache get`, `lake build` (10 to 60 minutes). No `sorry`, no `native_decide`; axioms propext, Classical.choice, Quot.sound.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
