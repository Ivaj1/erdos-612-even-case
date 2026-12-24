/- Adapted from Layer/Check.lean for (ii), with h up to 42 and halved input costs. -/
import Layer.Words

/-!
Certificate format for Erdős #612(ii). For three successive sizes b,c,e put
u = b+c+e-d. Record a deficit for the pair c,e and u, with phase i mod 3.
Only 1 ≤ u ≤ U needs a table. Zero denotes the reset state.

At phase i the three coordinates sum to R = d+U. In cyclic order starting
at i they are c,e,R-c-e. A step at excess w moves U-w units from the last
coordinate to the first. In the flattened square grid this is a single
shift. Thus a single kernel comparison tests all pairs c,e simultaneously.
-/
namespace E612.Odd
open Words

structure Table where
  d : Nat
  k : Nat
  h : Nat
  U : Nat
  xyz : Nat → Nat
  hint : Nat → Nat → Nat
  cost : Nat → Nat → Nat

namespace Table
variable (T : Table)

def R := T.d + T.U
def N := (T.R + 1) * (T.R + 1)
def M := 2 * (T.U + 1) - T.h
def next (i : Nat) := if i = 2 then 0 else i + 1

/-- All three coordinates are offset by R, including on the unused half of the grid. -/
def C (i : Nat) := cut T.N 2047 (T.xyz i)
def Q (i u : Nat) := cut T.N 31 (T.hint i u)
def A (i u : Nat) := cut T.N 127 (T.cost i u)
def S (i : Nat) := T.C i + T.C (next i)
def const (a : Nat) := ones T.N * a
def empty (x : Nat) := (T.const H &&& x) == 0

def shape : Bool :=
  T.d ≤ 400 && T.U ≤ 60 && T.k ≤ 25 && T.h ≤ 42 &&
  T.h ≤ 2 * (T.U+1) && T.M + 2 ≤ 2 * T.d

def grid : Bool :=
  T.C 0 + T.C 1 * (T.R+1) == stairs T.N + T.const (T.R * (T.R+2)) &&
  T.C 0 + T.C 1 + T.C 2 == T.const (4*T.R) &&
  T.empty (ge T.N (T.C 0) (T.const (2*T.R+1))) &&
  T.empty (ge T.N (T.const T.R) (T.C 0 + T.const 1))

/-- The hint is only a lower bound for the clique size. -/
def entry (i u : Nat) : Bool :=
  T.empty (ge T.N (T.A i u) (T.const (T.M+1))) &&
  T.empty (ge T.N (T.C i) (T.const (T.R+1)) &&&
    ge T.N (T.Q i u * u + T.const T.R) (T.C i + T.const u))

def align (i w : Nat) : Nat :=
  let a := T.cost (next i) w
  let z := T.U - w
  cut T.N 127 (if i = 0 then a >>> (24*z)
    else if i = 1 then a >>> (24*(T.R*z))
    else a <<< (24*((T.R+1)*z)))

def target (i w : Nat) : Nat :=
  ge T.N (T.C i) (T.const (T.R+1)) &&&
  ge T.N (T.C (next i)) (T.const (T.R+1)) &&&
  ge T.N (T.const (T.R + T.k*w)) (T.C (next i)) &&&
  ge T.N (T.const (2*T.R + T.d+w)) (T.S i + T.const 1)

def source (i u : Nat) : Nat :=
  ge T.N (T.const (T.R + T.k*u)) (T.C i) &&&
  ge T.N (T.const (2*T.R + T.d+u)) (T.S i + T.const 1)

def pair (i u w : Nat) : Nat :=
  ge T.N (T.const (2*T.R + T.k * max u w))
    (T.S i + T.Q i u * (w-u) + T.Q (next i) w * (u-w))

/-- Look for a violation of the telescoping inequality among all admissible pairs. -/
def step (i w u : Nat) : Bool :=
  if u = 0 then
    T.empty (T.target i w &&& ge T.N (T.const T.h) (T.align i w + T.const (2*w+1)))
  else
    T.empty (T.target i w &&& T.source i u &&& T.pair i u w &&&
      ge T.N (T.A i u + T.const T.h) (T.align i w + T.const (2*w+1)))

def row (i w : Nat) : Bool :=
  T.entry i w && (List.range (T.U+1)).all (T.step i w)

structure Checked : Prop where
  shape : T.shape = true
  grid : T.grid = true
  rows : ∀ i < 3, ∀ w < T.U, T.row i (w+1) = true

end Table
end E612.Odd
