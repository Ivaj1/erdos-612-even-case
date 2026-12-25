import Odd.HexClaim

/-! Specification and soundness of the separate exploratory integer scan.
No C++ result is assumed in a graph theorem. -/
namespace E612.Odd.Hex.Scan
open Scalar

abbrev Debt := ℕ → ℕ → ℕ → ℕ

def first (r d U x y w : ℕ) :=
  if y = 2*r*w then U+1 else
    max (max 1 (x+y+1-d)) ((x*w-1)/(2*r*w-y)+1)

structure Certificate (r t U : ℕ) (D : Debt) : Prop where
  cap : ∀ x y p, D x y p ≤ U+1-t
  tail : ∀ x y p, U < p → D x y p = 0
  mono : ∀ x y p q, 1 ≤ p → p ≤ q → q ≤ U → D x y q ≤ D x y p
  check : ∀ x y w, 1 ≤ x → 1 ≤ y → 1 ≤ w → w ≤ U →
    x+y < t*(3*r-1)+w → y ≤ 2*r*w →
    D x y (first r (t*(3*r-1)) U x y w)+t ≤ D y (t*(3*r-1)+w-x-y) w+w

variable {r t U x y p w d : ℕ} {D : Debt}

theorem first_le (hx : 1 ≤ x) (hw : 1 ≤ w) (h : x+y < d+p)
    (pair : x*w+y*p ≤ 2*r*p*w) :
    1 ≤ first r d U x y w ∧ first r d U x y w ≤ p := by
  have pos := Nat.mul_pos hx hw
  rw [mul_right_comm (2*r)] at pair
  have lt : y < 2*r*w := by
    by_contra! he
    have := Nat.mul_le_mul_right p he
    omega
  have pay : x*w ≤ p*(2*r*w-y) := by
    rw [Nat.mul_sub,Nat.mul_comm p (2*r*w),Nat.mul_comm p y]
    omega
  have le := (Nat.div_lt_iff_lt_mul (show 0 < 2*r*w-y by omega)).mpr
    (show x*w-1 < p*(2*r*w-y) by omega)
  have pp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) le
  unfold first
  rw [ite_eq_right lt.ne]
  omega

theorem sound (hr : 2 ≤ r) (ht : 1 ≤ t) (hU : t ≤ U) (ok : Certificate r t U D) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let d := t*(3*r-1)
  let u := excess d n a
  let P (i : ℕ) := (D (a i) (a (i+1)) (u i):ℤ)
  have pi : Function.Periodic u n := h.pu
  have rep : Function.Periodic P n := by
    intro i
    unfold P
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),pi i]
  apply (not_lt_of_ge (sum_caps (by decide : (0:ℤ)<1) P rep pi (t:=t) ?_))
    ((Phase.deficit hr rfl h).mp bad)
  intro i
  have eq : a i+a (i+1)+a (i+2) = d+u (i+1) := h.eq i
  have prev : a i+a (i+1) < d+u i := by
    have live := h.live (i+(n-1))
    unfold u excess
    omega
  have next : a i+a (i+1) < d+u (i+1) := by have := h.live (i+2);omega
  have c := ok.cap (a i) (a (i+1)) (u i)
  unfold P
  rw [show i+1+1=i+2 by omega]
  by_cases big : U < u (i+1)
  · omega
  have test := ok.check _ _ _ (h.live i) (h.live (i+1)) (h.full (i+1))
    (not_lt.mp big) next ((relax h).bound i)
  change D (a i) (a (i+1)) (first r d U (a i) (a (i+1)) (u (i+1)))+t ≤
    D (a (i+1)) (d+u (i+1)-a i-a (i+1)) (u (i+1))+u (i+1) at test
  rw [show d+u (i+1)-a i-a (i+1)=a (i+2) by omega] at test
  by_cases old : U < u i
  · rw [ok.tail _ _ _ old]
    omega
  obtain ⟨lo,hi⟩ := first_le (U:=U) (h.live i) (show 1 ≤ u (i+1) from h.full _) prev (h.pair i)
  have := ok.mono (a i) (a (i+1)) _ _ lo hi (not_lt.mp old)
  omega

end E612.Odd.Hex.Scan
