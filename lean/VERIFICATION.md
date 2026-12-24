# Checking Erdős #612(i) in Lean

The base is [Ivaj1/erdos-612-even-case at dc13215](https://github.com/Ivaj1/erdos-612-even-case/commit/dc1321593eb09052227e9edadd90186bea4269b0).
The toolchain and dependency revisions are unchanged. From this directory run

```sh
lake exe cache get
lake build
lake env lean Tests.lean
```

Lean 4.37.1 and Mathlib v4.37.1 are pinned. The default build includes
`Classification.lean`. It checks every certificate and prints the axioms of
the positive cases and classification. The expected set is `propext`,
`Classical.choice`, and `Quot.sound`. The tests use both directions and check
that three deliberately damaged inputs are rejected. An optional second
pass through the Lean kernel can replay just the new modules by running

```sh
lake env leanchecker --verbose Layer.Words Layer.Check Layer.Load Layer.Sound Layer.Tables
lake env leanchecker --verbose Layer.Bound Classification
```

## Recorded checks

The [Lake build](../out/lean/build.txt) and [tests and axiom audit](../out/lean/audit.txt)
were run in a cloud workspace on 24 December 2026 with the pinned versions.
The build reused the freshly rebuilt E612full module. Its warning concerns
the legacy import of Mathlib. The [kernel replay](../out/lean/replay.txt)
checks the seven new modules against their imports. It does not rebuild
Mathlib from scratch. The [regeneration log](../out/lean/regeneration.txt)
records a separate comparison against the committed data.

The [23 December review](https://erdosproblemaday.com/submission/0skk0b)
applies to the base commit. This formalisation update is for part (i) only.

## Statements

The [original conjecture on page 78](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=6)
fixes integers r and d greater than one. Its graphs are finite, connected,
simple, have minimum degree **equal** to d, and contain no clique of size 2r.
The coefficient of n is 2(r−1)(3r+2)/((2r²−1)d). In Lean, `EPPTAt`
quantifies the constant and a threshold for n before the graph. The lemma
`eppt_iff_even` proves equivalence to the repository's unchanged
`EvenConjAt`. Graphs below the threshold are covered by increasing the
constant, since a diameter of D requires at least D+1 vertices.

All names are in the `E612` namespace.

| Declaration | Conclusion |
|---|---|
| `erdos612_even_iff` | For r ≥ 2, t ≥ 1 and d = t(r−1)(3r+2), the bound holds iff (t = 1 and r ≤ 10) or (t = 2 and 3 ≤ r ≤ 5). |
| `erdos612_even_classification` | For r,d ≥ 2 and (r−1)(3r+2) dividing d, `EvenConjAt r d` holds iff (r,d) belongs to the explicit list of twelve pairs. |
| `erdos612_eppt_classification` | Same list with the asymptotic formulation `EPPTAt r d`. |
| `erdos612_even_true` | Every listed case satisfies `SharpAt`, with additive constant 1. |
| `erdos612_even_false_all` | The original refutation covers all other admissible multipliers. |

## From layers to a small certificate

The original `exists_layers` proof is retained with a stronger version
`exists_layers_first` that also records d ≤ n₁, since all neighbours of the
starting vertex are in layer 1. The original `even_of_pot` and the table for
r = 2, d = 8 remain available. Both certificate methods share the final
conversion from a layer sum to a graph bound in `sharp_of_seq`.

Set k = 2r−1, p = t(2r²−1) and h = 3p−2d. Write b,c,e,f for four consecutive
positive layer sizes and s,v for the clique numbers of the two middle layers.
Set u = b+c+e−d and w = c+e+f−d. In [Layer/Bound.lean](Layer/Bound.lean),
`excess` derives u ≥ 1 and c ≤ su from (S), and likewise w ≥ 1 and e ≤ vw.
If w ≥ u, the first witness y in (P) gives c+e ≤ su+yw, with s+y ≤ k.
Consequently c+e+s(w−u) ≤ kw. In the other order the second witness gives
c+e+v(u−w) ≤ ku. The lemma `joint` combines these statements.

The certificate assigns a nonnegative deficit Aᵢ(c,e,u) to a triple. The
phase i cycles through 0,1,2. The checker verifies the following inequality
on all eligible transitions, with i′ the next phase.

```text
Aᵢ(c,e,u) + h ≤ Aᵢ′(e,f,w) + 2w
```

It also verifies the initial inequality with zero incoming deficit. It
bounds each deficit by M = 2(U+1)−h. Excess above U has deficit zero.
For w > U the bound M pays for the transition. For u > U the initial
inequality suffices. Thus the proof covers all sizes of layers.

Summing over the D−1 triples in D+1 layers gives
3p(D−1) ≤ twice the sum of all triples + M. For D ≥ 1 the sum of all
triples is 3n minus 2n₀+n₁+n_{D−1}+2n_D, where n is the sum of the layers.
Their positivity, n₁ ≥ d and the checked inequality M+2 ≤ 2d imply
p(D+1)+4 ≤ 2n+2p. The proof treats D = 0 separately. This proves
D ≤ 2n/p + 1.

## How the kernel checks a whole grid at once

[Layer/Check.lean](Layer/Check.lean) defines the Boolean checks.
[Layer/Sound.lean](Layer/Sound.lean) proves their pointwise meaning.
A hint q for c,u is only used after verifying qu < c+u for c > 0. Together
with c ≤ su this implies q ≤ s. The analogous hint for e,w is at most v.
Replacing the clique numbers in the combined inequality by these lower
bounds gives a necessary condition. Checking this larger set of transitions
is sufficient. The search for witnesses can use any algorithm.

Write R = d+U. Store c,e,R−c−e cyclically as x,y,z and flatten the grid at
j = x+(R+1)y. The shift to the next grid is U−w, R(U−w) or −(R+1)(U−w)
according to the phase. The code checks the coordinate data, proves both
the indexing and the shifts, and restricts tests to the required cells.
[Layer/Words.lean](Layer/Words.lean) proves that a packed comparison has the
correct bit in every 24-bit cell. The proof establishes the size limits for
each operand so a neighbouring cell cannot change the comparison.

[Layer/Load.lean](Layer/Load.lean) expands run-length data into natural number
literals. Each pair of characters encodes a value and a run length minus one.
The alphabet is ASCII 48 through 112, skipping 92. The loader contributes
only data. The definitions are excluded from C code generation to avoid
converting giant literals to decimal. Ordinary kernel reduction still unfolds
them. [Layer/Tables.lean](Layer/Tables.lean) contains 717 row proofs by
`decide +kernel` plus the shape and grid checks. Each row handles one phase
and one positive w, testing all u from the initial case through U.

| r | t | d | U | M | rows |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 22 | 8 | 11 | 24 |
| 3 | 2 | 44 | 18 | 24 | 54 |
| 4 | 1 | 42 | 11 | 15 | 33 |
| 4 | 2 | 84 | 24 | 32 | 72 |
| 5 | 1 | 68 | 14 | 19 | 42 |
| 5 | 2 | 136 | 32 | 44 | 96 |
| 6 | 1 | 100 | 18 | 25 | 54 |
| 7 | 1 | 138 | 21 | 29 | 63 |
| 8 | 1 | 182 | 26 | 37 | 78 |
| 9 | 1 | 232 | 30 | 43 | 90 |
| 10 | 1 | 288 | 37 | 55 | 111 |

## Optional regeneration

The original `certificates.json` contains negative witnesses. The base commit
includes generators and logs for the other positive instances and excludes
their temporary binary tables. The eleven new witnesses use the same local
conditions with the excess coordinates above. They are included in Lean
source, so the build needs no Python, Rust or external table checker.

With Python 3 and a C++17 compiler available, run `python3 tools/tables.py --check`
to compare regenerated data and proof text byte for byte. Omit `--check`
to rewrite the generated file. The generator uses suffix maxima to search
for witnesses. Lean independently checks every comparison needed for the
proof, including the initial case and both cutoff boundaries.
