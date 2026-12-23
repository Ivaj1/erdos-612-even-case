# Blocks: Lemmas 1 to 3 and the first tables

This file belongs to PROOF.md, which contains the full theorem. Notation: r ≥ 2, k = 2r-1, d0(r) = (r-1)(3r+2), d = t·d0(r), and

> (EPPT_{r,d}) there is a constant C such that every connected K_{2r}-free graph with n vertices and minimum
> degree d has diameter at most  2(r-1)(3r+2)/(2r²-1) · n/d + C.

The tables below (r = 2 to 6, t ≥ 3) are also in `certificates.json` together with all further rows; `check_all.py` checks them.

## Blocks

Let k = 2r-1. A *block* for degree d is a cyclic sequence of p ≥ 2 pairs (a_i, g_i) of positive integers with,
for q_i = ⌈a_i/g_i⌉ and indices modulo p,

1. g_i + g_{i+1} ≤ k;
2. a_{i-1} + a_i + a_{i+1} - q_i ≥ d;
3. a_0 < d, a_0 + q_0 ≤ d + a_1, g_0 + 2 ≤ k, g_{p-1} + 2 ≤ k (only used at the two ends).

**Lemma 1 (graphs).** Let N = a_0 + … + a_{p-1}. For every m ≥ 1 there is a connected K_{2r}-free graph with
minimum degree exactly d, diameter at least mp+1 and at most mN + 4d vertices.

*Proof.* Take layers 0, 1, …, mp+1. Layer 0 has 2(d-a_0) vertices split into 2 equal classes, layers 1..mp repeat
the block m times (a_i vertices split into g_i classes, each of size at most q_i), the last layer has 2d vertices in
2 classes of size d. Join two vertices when they are in consecutive layers, or in the same layer but in different
classes.
- *Cliques.* A clique lies in two consecutive layers and has at most one vertex in each class, so it has at most
  g_i + g_{i+1} ≤ k = 2r-1 vertices (at the ends use g_0+2 ≤ k and g_{p-1}+2 ≤ k).
- *Degrees.* A vertex of a class of size c in layer i has degree (sizes of layers i-1, i, i+1) - c. In layer 0 this is
  2(d-a_0) + a_0 - (d-a_0) = d exactly. In layer 1 it is at least 2(d-a_0) + a_0 + a_1 - q_0 ≥ d by 3. In the last
  layer it is at least 2d - d. In layer mp it is at least a_{p-2} + a_{p-1} + 2d - q_{p-1} ≥ d, as q ≤ a. In every
  other layer it is at least d by 2.
- *Diameter.* Consecutive layers are completely joined, so the graph is connected. Every edge changes the layer
  number by at most 1, so a vertex of layer 0 and one of the last layer are at distance at least mp+1. ∎

**Lemma 2 (excess).** If 2N < (2r²-1)·p·t and d = t·d0(r), then (EPPT_{r,d}) is false.

*Proof.* The coefficient divided by d is 2/((2r²-1)t). With M = (2r²-1)t the claimed bound gives, for all m,
mp + 1 ≤ 2(mN+4d)/M + C. As 2N ≤ Mp - 1, this gives m/M ≤ 8d/M + C, false for large m. ∎

**Lemma 3 (additivity).** Let (a_i, g_i) and (a'_i, g_i) be blocks for degrees d and d' with the same p and the same
g_i. Then (a_i + a'_i, g_i) is a block for degree d + d'.

*Proof.* ⌈(x+y)/g⌉ ≤ ⌈x/g⌉ + ⌈y/g⌉, so 2 and 3 add up; 1 does not involve the sizes. ∎

The defect 2N - (2r²-1)pt is also additive. So one table with rows t = b, b+1, …, 2b-1, all with negative defect,
settles every t ≥ b: write t = cb + u with b ≤ u ≤ 2b-1 and add c copies of row b to row u.

## Tables

Each table lists g and then, for each t, the sizes a_i, the sum N and the defect 2N - (2r²-1)pt < 0.
Conditions 1, 2, 3 are checked by adding three consecutive numbers.

Example, r = 3, t = 3 (d = 66): the entries 51, 10, 10 with g = 3, 2, 2: the middle layer has classes of size 5
and 51 + 10 + 10 - 5 = 66.

### r = 2, period 7, all t ≥ 3

g = 1 2 1 1 1 2 1

- t = 3, d = 24: a = 1 23 12 1 12 23 1  (N = 73, defect -1)
- t = 4, d = 32: a = 1 31 16 1 16 31 1  (N = 97, defect -2)
- t = 5, d = 40: a = 1 39 20 1 20 39 1  (N = 121, defect -3)

### r = 3, period 23, all t ≥ 3

g = 2 3 2 2 3 2 2 3 2 3 2 3 2 2 3 2 2 3 2 3 2 3 2

- t = 3, d = 66: a = 22 51 10 10 51 22 4 42 34 7 28 45 8 17 50 16 8 46 28 7 34 42 4  (N = 586, defect -1)
- t = 4, d = 88: a = 28 69 14 12 69 30 4 56 47 9 35 62 12 20 66 24 10 60 38 9 44 57 6  (N = 781, defect -2)
- t = 5, d = 110: a = 36 84 18 17 84 37 8 69 56 13 46 75 14 28 82 28 14 75 46 12 56 70 8  (N = 976, defect -3)

### r = 4, period 29, t = 3 only

g = 3 4 3 3 4 3 3 4 3 3 4 3 3 4 3 4 3 4 3 3 4 3 3 4 3 4 3 4 3

- t = 3, d = 126: a = 56 86 6 36 96 18 18 96 36 6 86 56 3 68 72 12 45 84 18 30 88 30 18 84 45 12 72 68 3  (N = 1348, defect -1)

### r = 4, period 45, all t ≥ 4

g = 3 4 3 3 4 3 3 4 3 3 4 3 3 4 3 4 3 4 3 3 4 3 3 4 3 3 4 3 4 3 4 3 3 4 3 3 4 3 3 4 3 4 3 4 3

- t = 4, d = 168: a = 74 115 8 48 128 24 24 128 48 8 115 75 3 91 98 12 61 116 20 39 122 38 21 116 60 12 100 81 14 78 102 14 57 116 24 36 120 42 21 112 63 14 95 92 4  (N = 2789, defect -2)
- t = 5, d = 210: a = 93 144 10 60 160 30 30 161 60 9 144 93 4 115 120 15 79 143 24 51 152 45 28 147 72 15 128 99 16 99 128 15 72 147 28 45 152 51 24 143 79 15 120 115 4  (N = 3484, defect -7)
- t = 6, d = 252: a = 111 172 12 72 192 36 36 192 72 12 172 111 6 137 144 19 94 171 30 61 183 54 33 176 87 18 155 118 19 120 153 18 87 176 33 54 183 61 30 171 94 19 144 137 6  (N = 4181, defect -8)
- t = 7, d = 294: a = 130 202 13 84 225 42 41 226 84 12 202 131 5 160 169 22 109 200 35 71 212 64 40 204 101 23 178 138 24 138 178 23 101 204 40 64 212 71 35 200 109 22 169 160 6  (N = 4879, defect -7)

### r = 5, period 22, t = 3 only

g = 3 2 5 4 1 4 5 2 3 6 1 3 6 3 3 6 3 3 6 3 1 6

- t = 3, d = 204: a = 78 2 125 102 3 102 125 2 78 150 1 54 167 11 30 173 30 11 167 54 1 150  (N = 1616, defect -2)

### r = 5, period 19, all t ≥ 4

g = 4 5 4 4 5 4 4 5 4 4 5 4 4 5 4 5 4 5 4

- t = 4, d = 272: a = 103 183 23 72 195 44 44 195 72 23 183 103 12 160 132 13 132 160 12  (N = 1861, defect -2)
- t = 5, d = 340: a = 127 221 37 92 235 60 60 235 92 36 221 128 23 195 161 25 160 195 24  (N = 2327, defect -1)
- t = 6, d = 408: a = 153 265 43 111 282 72 72 282 111 43 265 153 29 234 192 30 192 234 29  (N = 2792, defect -2)
- t = 7, d = 476: a = 178 311 50 128 330 84 83 330 129 50 310 178 33 274 224 34 225 274 32  (N = 3257, defect -3)

### r = 6, period 28, all t ≥ 3

g = 3 8 2 3 8 3 3 8 3 3 8 3 2 8 3 4 7 4 4 6 5 4 5 6 4 4 7 3

- t = 3, d = 300: a = 92 236 2 63 256 13 36 263 34 15 256 61 4 237 89 4 208 118 4 179 147 4 150 176 4 121 206 3  (N = 2981, defect -2)
- t = 4, d = 400: a = 121 316 3 83 342 18 46 352 46 18 342 83 3 316 121 4 276 160 4 237 199 4 198 238 4 159 277 4  (N = 3974, defect -4)
- t = 5, d = 500: a = 150 398 2 101 431 22 58 440 57 22 429 103 3 396 151 4 346 200 4 297 249 4 248 298 4 199 348 3  (N = 4967, defect -6)

This covers r = 2, 3, 6 for all t ≥ 3, and r = 4, 5 for t = 3 and for all t ≥ 4. ∎
