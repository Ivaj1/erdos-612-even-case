# Erdős Problem 612, part (i): for which r and d the conjecture is true

Put d0(r) = (r-1)(3r+2) and p(r,t) = t(2r²-1). For d = t·d0(r), part (i) of the conjecture of Erdős, Pach, Pollack and
Tuza (1989) says, for fixed r and d:

> (EPPT_{r,d}) there is C such that every connected K_{2r}-free graph with n vertices and minimum degree d has diameter
> at most 2(r-1)(3r+2)/(2r²-1)·n/d + C, that is, at most 2n/p(r,t) + C.

**Theorem.** Let r ≥ 2, t ≥ 1, d = t·d0(r).
- **(A)** (EPPT_{r,d}) is false in every case except t = 1, r ≤ 10 and t = 2, 3 ≤ r ≤ 5 (twelve pairs).
- **(B)** (EPPT_{r,d}) is true, with C = 1 and for minimum degree at least d, in all twelve exceptional cases.

In particular, for r ≥ 11 it is false for every admissible d, and for r = 2 (K_4-free graphs) it is true for d = 8 and
false for d = 16, 24, 32, …

**Formal status.** Lean 4 proves (A) and the classification for minimum degree
exactly d. It proves (B) with additive constant 1 at that exact degree.
The written proof also applies to minimum degree at least d. The original
degree-8 case uses Lemma 5 below. For the other eleven cases Lean uses
[an alternative potential on triples](lean/VERIFICATION.md) derived from
the same Lemma 4. The code checks the certificate inequalities in the kernel.
The two earlier external computations remain independent cross-checks.

This decides part (i) of Problem 612 for every r and every admissible d. Part (ii), on K_{2r+1}-free graphs, is not treated here.

**What was known.**
- Czabarka, Singgih and Székely (JCTB 151 (2021) 38-45, arXiv:2009.02611): (A) for every r ≥ 2 when d > 2(2r-3)·d0(r). They write that the range d0(r) ≤ d ≤ 2(2r-3)·d0(r) "is still open".
  Lean: github.com/hongjin-he/erdos-lean shows that for every r ≥ 2 the conjecture fails for some d.
- Cambie and Jooken (arXiv:2502.08626): (A) for r = 2, d = 16; and (B) for r = 2, d = 8 for 3-colourable graphs. For K_4-free graphs they leave the value at d = 8 open and call it likely.
- Hangdi Chen and Yaojun Chen (arXiv:2609.03346) disprove the amended conjecture of Czabarka, Singgih and Székely for (2r-1)-colourable graphs with r ≥ 4 and d ≥ 5(2r-1)⁴, which again gives (A) for large d.
  A remark there, without details, claims a smaller bound of order 25(2r-1)² for larger r; for r ≥ 10 this would touch the upper end of the range left open in 2021.
- K. Kitamura (github.com/KitaKen1/erdos-612-lean): claims in Lean for fixed cliques, among them K_6-free graphs with d = 2200 against the amended conjecture, outside that range.
- Two submissions of 22 December 2026 by ToskElCalcetin at erdosproblemaday.com treat other cases of the same problem: 88bpgm (the first-order term of the best coefficient for large r and large d) and
  q7cs6w (K_4-free graphs with odd minimum degree, exact coefficient). Neither covers an admissible d in the range above.
- The method of part (B), an integer potential on windows of layer sizes with a cap on the sizes, is used for K_5-free graphs in section 2.3 of the working report erdosproblemaday.com/report/612.

New, as far as we could find: (A) for all d in the range left open in 2021 except d = 16 for r = 2, and (B). The cases t ≥ 3, r ≤ 6 of (A) were in our earlier note github.com/Ivaj1/erdos-612-small-degrees.

## 1. Negative cases: blocks

`BLOCKS.md` (same folder) gives Lemmas 1-3: blocks of complete multipartite layers, the excess criterion
2N < (2r²-1)·(period)·t, and additivity of blocks with the same class numbers. The tables are in `certificates.json`:

- r = 3, 4, 5: rows for all t ≥ 3 (as in `BLOCKS.md`); r = 6: t ≥ 3; r = 7: t = 2 and t ≥ 3; r = 8, …, 11: rows t = 2, 3, so all t ≥ 2 (r = 11, t = 1 is below).
- 12 ≤ r ≤ 65: one row with t = 1 for each r. By additivity it gives all t ≥ 1.

**Blocks with shared colours** (r = 2, t = 2; r = 6, t = 2; r = 11, t = 1). Layer i has a_{i,c} vertices of colour c, for 2r-1 colours; two
vertices are adjacent when their layers differ by at most 1 and their colours differ. The graph is (2r-1)-coloured, so
K_{2r}-free. A vertex of colour c in layer i has degree S_{i-1}+S_i+S_{i+1} - (a_{i-1,c}+a_{i,c}+a_{i+1,c}), S = layer sizes.
Ends are capped by layers with two classes of size d. The rest is as in Lemma 1, under conditions that `check_all.py` and Lean test on the data: every vertex has degree at least d,
some vertex has degree exactly d, every vertex has a neighbour in the previous layer, and (tested in Lean) the first and last layers contain colours that join them to both classes of the caps. Data: r = 2, d = 16: 62 layers, 432
vertices, defect -4. r = 6, d = 200: 181 layers, 12848 vertices, defect 2·12848 - 142·181 = -6. r = 11, d = 350: 150 layers, 18074 vertices, defect 2·18074 - 241·150 = -2.

**The family for r ≥ 66.** Parameters J, γ, κ, μ, y; put w = μ+1, β = μ+6J+κ, d = d0(r), k = 2r-1 and

  z_h = w + hμ + 3h(h+1)/2 (0 ≤ h ≤ 2J), Z = z_{2J}, M = ⌈(d-2Z)/(y-1)⌉, T_u = z_u for u ≤ 2J, T_{2J+i} = Z + i(y-1).

The block has the triples of layers
- u = 0, …, 2J: sizes z_{2J-u}, d+β-z_u-z_{2J-u}, z_u with γ, k-γ, γ classes;
- u = 2J+1, …, 2J+M: sizes 1, d-T_{u-1}, T_u with 1, ⌈(d-T_{u-1})/y⌉, ⌈T_u/y⌉ classes;
- one last layer of size 1.

Class sizes are at most κ+3(2J-u), β, κ+3u in the first group and 1, y, y in the second. All windows are then equalities:
in the first group x+B+z = d+β, and z_{u+1}-z_u = μ+3(u+1) = β - (κ+3(2J-u-1)) gives the other two; in the second group
1+P+Q = d+y and T_{u-1}+P = d. The conditions left are
(1) z_h ≤ γ(κ+3h): the difference is concave in h, so h = 0 and h = 2J suffice;
(2) d+β-z_h-z_{2J-h} ≤ (k-γ)β: the left side is largest at h = J;
(3) ⌈P/y⌉+⌈Q/y⌉ ≤ k when P+Q = d+y-1: true if d < 3+(k-2)y;
(4) sizes are positive: 2Z+y < d, κ ≥ 1, and the middle sizes of the first group are at least 1;
(5) 2γ ≤ k (last part of triple u next to first part of triple u+1), γ+2 ≤ k and a_0+q_0 ≤ d+a_1 (ends of the block);
(6) 2y ≥ 2r+1 (used in the bound for the excess below).
The period is 3(2J+1+M)+1 and N = (2J+1)(d+β)+M(d+y)+1, so
2N-(2r²-1)·period = (2J+1)(2β-2r-1) + M(2y-2r-1) - 2r² + 3, and M(y-1) ≤ d-2Z+y-2 bounds this.
For r = r0+40n with 66 ≤ r0 ≤ 105 and n ≥ 0 take J = J0+5n, γ = γ0+18n, κ = κ0+n, μ = μ0+39n, y = ⌊(3r+5)/2⌋ (constants in
`certificates.json`). Each condition becomes a polynomial in n with non-negative coefficients; the checker and Lean verify them.
This is the case t = 1; for t ≥ 2 add t copies of the block (Lemma 3).

## 2. Positive cases: two local inequalities

Let G be connected, K_{2r}-free with minimum degree ≥ d, let x, x' be at distance D = diam G, and let L_i be the set of
vertices at distance i from x, n_i = |L_i|, s_i = ω(G[L_i]), k = 2r-1.

**Lemma 4.** For 1 ≤ i ≤ D-1:
- (S) s_i d ≤ s_i(n_{i-1}+n_{i+1}) + (s_i-1)n_i.
- (P) there is y with 0 ≤ y ≤ s_{i+1}, s_i+y ≤ k and (s_i+y)d ≤ s_i n_{i-1} + (s_i+y-1)(n_i+n_{i+1}) + y n_{i+2};
  and there is y with 0 ≤ y ≤ s_i, y+s_{i+1} ≤ k and (y+s_{i+1})d ≤ y n_{i-1} + (y+s_{i+1}-1)(n_i+n_{i+1}) + s_{i+1} n_{i+2}.

*Proof.* (S): take a largest clique K of G[L_i] and add the degrees of its vertices. A vertex of L_{i±1} is counted at
most s_i times, a vertex of L_i at most s_i-1 times (else K could be enlarged), and other vertices never.
(P), first part: take a largest clique of G[L_i] and extend it to a maximal clique K of G[L_i ∪ L_{i+1}]. Then
|K∩L_i| = s_i; put y = |K∩L_{i+1}|. Add the degrees over K: a vertex of L_{i-1} is counted at most s_i times, one of
L_i ∪ L_{i+1} at most |K|-1 times because K is maximal, one of L_{i+2} at most y times. The second part starts from a
largest clique of G[L_{i+1}]. ∎

**Lemma 5.** Fix (r,t), p = p(r,t), and m with 2(m+1)-p ≥ 2p-4. Suppose there is a function φ(b,c,s,x) on
1 ≤ b,c ≤ m, 1 ≤ s ≤ min(k,c), 0 ≤ x ≤ X with 4-2p ≤ φ ≤ min(0, 2(b+c)-2p) such that, whenever e ≤ m, e ≥ lo(b,c,s)+x and v ≤ min(k,e),

  φ(c,e,v,x') ≤ φ(b,c,s,x) + 2e - p,

where lo(b,c,s) is the least size of the next layer allowed by (S), and x' is the least x < X for which the size lo(c,e,v)+x
passes (P) for the window (b,c,e,·) with clique numbers s for the layer of size c and v for the layer of size e, or X if there is none.
(If a next size passes (S) or (P), so does every larger one, since it only occurs on the right-hand sides. So the state (b,c,s,x) means: the last two layers have sizes b, c, the last one has clique number s,
and the next one has size at least lo(b,c,s)+x.) Then 2n ≥ p(D+1) - (2p-4), so D ≤ 2n/p + 1.

*Proof.* Cut the sequence n_0, …, n_D at the layers larger than m. Each of them contributes 2n_i - p ≥ 2p-4. In a segment of
layers of size at most m, the sum of 2n_i - p over the segment is at least φ of its last state (induction, starting from
2(b+c)-2p), so at least 4-2p; segments of length 0, 1, 2 satisfy the same bound directly. There is at most one more segment
than there are large layers. ∎

So (B) for (r,t) follows from a table φ. It is found by value iteration (`lower/src/main.rs`) and checked by a separate
program that tests (S) and (P) literally on every transition (`verify/src/main.rs`); what it checks implies the hypothesis
`Pot` of the Lean theorem `even_of_pot` (it asks slightly more: φ ≤ 0). For small cases `check_lower.py`
recomputes everything in Python with numpy.

## 3. Original external checks for (B)

These counts refer to the earlier Rust programs. The [Lean checks](lean/VERIFICATION.md) use different states and include all certificate data.

| r | d | cap m on layer sizes | transitions checked | result |
|---|---|---|---|---|
| 2 | 8 | 9 | 1,234 | no violation, min φ = 4-2p |
| 3 | 22 | 24 | 73,331 | no violation, min φ = 4-2p |
| 3 | 44 | 49 | 795,490 | no violation, min φ = 4-2p |
| 4 | 42 | 45 | 1,063,098 | no violation, min φ = 4-2p |
| 4 | 84 | 91 | 10,399,824 | no violation, min φ = 4-2p |
| 5 | 68 | 72 | 7,565,773 | no violation, min φ = 4-2p |
| 5 | 136 | 145 | 71,713,802 | no violation, min φ = 4-2p |
| 6 | 100 | 105 | 37,158,815 | no violation, min φ = 4-2p |
| 7 | 138 | 144 | 137,031,477 | no violation, min φ = 4-2p |
| 8 | 182 | 189 | 428,329,063 | no violation, min φ = 4-2p |
| 9 | 232 | 240 | 1,140,657,162 | no violation, min φ = 4-2p |
| 10 | 288 | 297 | 2,781,764,634 | no violation, min φ = 4-2p |

The numbers of transitions depend on the table that is checked (transitions whose bound is non-negative are skipped), so they differ slightly for another X. The value min φ = 4-2p is attained
already by the start state b = c = 1; what matters is that no smaller value occurs. The outputs of a complete run are in `out/run_all.txt`.

Second way (`second/src/main.rs`): the exact minimum of Σ(2n_i - p) over all sequences of sizes in [1,m] with clique numbers that satisfy every (S) and (P), with the exact bound for the next layer as part of the state (no X). It is 4-2p in all
twelve cases; outputs in `out/second.txt`. As a control, the same method does not converge for cases of (A), for example r = 2, t = 2 and r = 3, t = 3.

## 4. How to run

- `python check_all.py` (standard library, seconds): all of (A).
- `lean/E612full.lean` (Lean 4.37.1 + Mathlib, `cd lean`, `lake exe cache get`, `lake build`, 10 to 60 minutes, depending on the machine):
  `erdos612_even_false_all` is (A); `erdos612_even_false_large` is the case r ≥ 11; `even_of_pot` is Lemma 4 + Lemma 5;
  `even_two_eight` is (B) for r = 2, d = 8. The same build checks `lean/Classification.lean`.
  Its `erdos612_even_iff` proves both directions for every r and t. Run
  `lake env lean Tests.lean` for additional tests and an axiom audit.
- `python check_lower.py 2 1`, `python check_lower.py 3 1` (needs numpy; seconds and under a minute).
- All twelve cases (Rust, no packages): build `lower`, `verify` and `second` with `cargo build --release`, then `sh run_all.sh LOWER VERIFY THREADS` (it contains the parameters r, t, m, X), and `second r t m THREADS` with the m of the table.
  X only limits what the table remembers: every X is sound, but if it is too small the iteration does not converge (for example X = 10 for r = 5, t = 2).
