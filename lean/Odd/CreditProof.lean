import Odd.CreditSound
import Odd.Catalog

/-! Clamp the first width before clamping the second. Large moves use
the diagonal slope above the boundary and the vertical slope below it.
Summing over all three phases removes any divisibility requirement on
the length of a deficient cyclic word. -/
namespace E612.Odd.Table.Credit
open Scalar
set_option maxHeartbeats 1300000
variable {T : Table} {K b i u w x y z a c r t : ℕ}

def base (T : Table) (i x y : ℕ) := height T i (min x T.R) (min y (T.R-x))
def val (T : Table) (i x y u : ℕ) :=
  base T i x y + addend T i (min x T.R) (min y (T.R-x)) (min u T.U)

theorem inside (h : x+y ≤ T.R) :
    base T i x y = height T i x y := by
  rw [base,min_eq_left (show x ≤ T.R by omega),min_eq_left (show y ≤ T.R-x by omega)]

theorem up (ok : Checked T K b) (hi : i < 3) (x y : ℕ) :
    base T i x y ≤ base T i x (y+1)+K := by
  by_cases h : x+y+1 ≤ T.R
  · rw [inside (by omega : x+y ≤ T.R),inside (by omega : x+(y+1) ≤ T.R)]
    exact (slopes ok hi h).1
  unfold base
  rw [min_eq_right (by omega : T.R-x ≤ y), min_eq_right (by omega : T.R-x ≤ y+1)]
  omega

theorem back (ok : Checked T K b) (hi : i < 3) (h : T.R ≤ x+y) :
    base T i (x+1) y ≤ base T i x y+K := by
  unfold base
  rw [min_eq_right (by omega : T.R-(x+1) ≤ y),min_eq_right (by omega : T.R-x ≤ y)]
  by_cases h' : x < T.R
  · rw [min_eq_left (by omega : x+1 ≤ T.R), min_eq_left h'.le,
      show T.R-x = T.R-(x+1)+1 by omega]
    exact (slopes ok hi (by omega : x+(T.R-(x+1))+1 ≤ T.R)).2
  rw [min_eq_right (by omega : T.R ≤ x+1),min_eq_right (by omega : T.R ≤ x),
      show T.R-(x+1) = T.R-x by omega]
  omega

theorem upMany (ok : Checked T K b) (hi : i < 3) (x : ℕ) (h : c ≤ z) :
    base T i x c ≤ base T i x z + K*(z-c) := by
  induction z, h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    rw [show z+1-c=z-c+1 by omega,Nat.mul_succ]
    have := up ok hi x z
    omega

theorem backMany (ok : Checked T K b) (hi : i < 3) (h : a ≤ x) (hy : T.R ≤ a+y ∨ a=x) :
    base T i x y ≤ base T i a y + K*(x-a) := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x h ih =>
    rw [show x+1-a=x-a+1 by omega,Nat.mul_succ]
    have := back ok hi (by omega : T.R ≤ x+y)
    have := ih (by omega)
    omega

theorem large (ok : Checked T K b) (hi : i < 3) (hu : 0 < u) (hw : T.U ≤ w)
    (eq : x+y+z = T.d+w) :
    val T i x y u + K*T.h ≤ val T (next i) y z w + K*w := by
  let a := min x (T.R-y)
  let q := min y T.R
  let c := T.R-a-q
  have hr : T.R = T.d+T.U := rfl
  have tri : a+q+c = T.R := by unfold c a q;omega
  have h₀ := rim ok hi tri
  have h₁ := backMany ok hi (show a ≤ x by unfold a;omega)
    (show T.R ≤ a+y ∨ a=x by unfold a;omega)
  have h₂ := upMany ok (next_lt hi) y (show c ≤ z by unfold c a q;omega)
  have h₃ : base T i a y = height T i a q := by
    unfold base
    rw [min_eq_left (show a ≤ T.R by omega),show min y (T.R-a) = q by unfold q a;omega]
  have h₄ : base T (next i) y c = height T (next i) q c := by
    unfold base
    rw [min_eq_left (by unfold c q;omega : c ≤ T.R-y)]
  rw [h₃] at h₁
  rw [h₄] at h₂
  have h₅ := Nat.mul_le_mul_left K (show T.U + (x-a) + (z-c) ≤ w by unfold a c q;omega)
  rw [Nat.mul_add,Nat.mul_add] at h₅
  have h₆ := peak ok hi (u:=min u T.U) (by have := ok.param;omega) (by omega)
    (show min x T.R+min y (T.R-x) ≤ T.R by omega)
  unfold val
  omega

theorem move (ok : Checked T K b) (hi : i < 3) (hk : T.k=2*r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hw : 0 < w)
    (eq : x+y+z = T.d+w) (pair : x*w+y*u ≤ 2*r*u*w) :
    val T i x y u + K*T.h ≤ val T (next i) y z w + K*w := by
  by_cases h : T.U ≤ w
  · exact large ok hi hu h eq
  have hr : T.R = T.d+T.U := rfl
  have lim : y < T.k*w := hk.symm ▸ (Catalog.ceiling_spec pair hx hw).1
  unfold val
  rw [inside (by omega : x+y ≤ T.R),inside (by omega : y+z ≤ T.R),
    min_eq_left (by omega : x ≤ T.R),min_eq_left (by omega : y ≤ T.R-x),
    min_eq_left (by omega : y ≤ T.R),min_eq_left (by omega : z ≤ T.R-y),
    min_eq_left (by omega : w ≤ T.U)]
  apply small ok hi hw (by omega) (by omega) (by omega) hx hy hz eq lim
  by_cases ha : u ≤ T.U
  · right; rw [min_eq_left ha,hk];exact pair
  · left;omega

def total (T : Table) (x y u : ℕ) := val T 0 x y u + val T 1 x y u + val T 2 x y u

theorem graph (ok : Checked T K b) (hr : 2 ≤ r) (ht : 0 < t)
    (hk : T.k=2*r) (hh : T.h=t) (hd : T.d=t*(3*r-1)) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let P := fun i => (total T (a i) (a (i+1)) (u i) : ℤ)
  have per : Function.Periodic P n := by
    intro i
    unfold P u
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i]
  apply not_lt_of_ge _ ((Phase.deficit hr rfl h).mp bad)
  apply Hex.sum_caps (K:=↑(3*K:ℕ)) (by have := ok.param;omega) P per h.pu
  intro j
  have step (i : ℕ) (hi : i < 3) := move ok hi hk (h.live j) (h.live (j+1)) (h.live (j+2))
    (h.full j) (h.full (j+1)) (by rw [hd];exact h.eq j) (h.pair j)
  have s₀ := step 0 (by decide)
  have s₁ := step 1 (by decide)
  have s₂ := step 2 (by decide)
  simp only [next, ite_true, ite_false, Nat.reduceEqDiff, Nat.reduceAdd, hh] at s₀ s₁ s₂
  have bound : total T (a j) (a (j+1)) (u j) + (3*K)*t ≤
      total T (a (j+1)) (a (j+2)) (u (j+1)) + (3*K)*u (j+1) := by
    unfold total u
    rw [Nat.mul_assoc, Nat.mul_assoc 3 K]
    omega
  unfold P
  exact_mod_cast bound

end E612.Odd.Table.Credit
