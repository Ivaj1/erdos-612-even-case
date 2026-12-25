import Odd.Orbit
/-! Combine both neighbours of one large width. Small letters x,y
are the two neighbours and p,q are their excesses. -/
namespace E612.Odd.Discharge
open Scalar
variable {r t B P x y p q : ℕ}

structure Star (r t B P x y p q : ℕ) : Prop where
  rank : 17 ≤ r
  low : 5 ≤ t
  top : t ≤ 9
  pos : 0 < P
  first : 0 < p
  last : 0 < q
  x0 : 0 < x
  y0 : 0 < y
  sum : x+B+y+t = 3*r*t+P
  left : x*P+B*p ≤ 2*r*P*p
  right : y*P+B*q ≤ 2*r*P*q
  large : 5*r*t ≤ 5*B+r

set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem table : ∀ t : Fin 10, ∀ P : Fin 14, ∀ s : Fin 47,
    5 ≤ t.val → 0 < P.val → 2*P.val ≤ 3*t.val → P.val < s.val →
    5*t.val ≤ 10*P.val+1 →
    85*P.val*(3*t.val-2*P.val) ≤
      17*(s.val-P.val)*(10*P.val+1-5*t.val)+5*P.val*(t.val-P.val) →
    s.val+3*P.val ≤ 5*t.val+1 →
    (s.val+3*P.val=5*t.val+1 ∧ s.val ≤ 25) ∨
    (s.val+3*P.val=5*t.val ∧ (P.val=t.val ∨ P.val+1=t.val)) := by
  decide +kernel

namespace Star
variable (h : Star r t B P x y p q)
include h

theorem flip : Star r t B P y x q p :=
  ⟨h.rank,h.low,h.top,h.pos,h.last,h.first,h.y0,h.x0,by linarith only [h.sum],
    h.right,h.left,h.large⟩

theorem star : (x+y)*P + B*(p+q) ≤ 2*r*P*(p+q) := by
  linarith only [h.left,h.right]

theorem room : B < 2*r*P := by
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  linarith only [h.left,Nat.mul_pos h.x0 h.pos]

theorem strict (lp : 2*P ≤ 3*t) : P < p+q := by
  have e : 2*r*P < x+y+B := by
    have a := h.rank
    by_cases c : t < P
    · linarith only [Nat.mul_le_mul_left r lp,h.sum,c]
    · have e := Nat.mul_le_mul_left r (show 2*P+t ≤ 3*t by omega)
      linarith only [e,h.sum,Nat.mul_le_mul_right t a,h.pos]
  by_contra! no
  have aux := Nat.mul_le_mul_right (2*r*P-B) no
  have b := h.room
  rw [Nat.mul_sub,Nat.mul_sub] at aux
  have z := Nat.mul_le_mul_left (p+q) b.le
  have w := Nat.mul_le_mul_left P b.le
  zify [z,w] at aux
  have c := h.star
  have v := Nat.mul_lt_mul_of_pos_right e h.pos
  zify at c v
  linarith only [aux,c,v]

theorem normalized (lp : 2*P ≤ 3*t) :
    85*P*(3*t-2*P) ≤ 17*(p+q-P)*(10*P+1-5*t)+5*P*(t-P) := by
  have b := h.strict lp
  have u : 5*t ≤ 10*P+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by have := h.rank;omega)
    linarith only [h.room,h.large]
  have add : t ≤ P+(t-P) := by omega
  have step := Nat.mul_le_mul_right (p+q-P) h.large
  have high := Nat.mul_le_mul_left (5*P*(t-P)) h.rank
  have mass := congrArg (· * P) h.sum
  have both := h.star
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r by have := h.rank;omega)
  zify [lp,u,b.le] at step high mass both add ⊢
  linarith only [step,high,mass,both,mul_le_mul_of_nonneg_left add (Int.natCast_nonneg P)]

theorem options :
    (125*t+(p+q-2)+1 ≤ 25*(p+q+3*P)) ∨
    (p+q+3*P=5*t ∧ (P=t ∨ P+1=t)) ∨
    (t=7 ∧ P=11 ∧ p+q=2) ∨
    (t=9 ∧ P=14 ∧ p+q ≤ 3) := by
  have := h.low;have := h.top;have := h.pos;have := h.first;have := h.last
  by_cases big : 5*t+2 ≤ p+q+3*P
  · left;omega
  by_cases lp : 2*P ≤ 3*t
  · have u : 5*t ≤ 10*P+1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < r by have := h.rank;omega)
      linarith only [h.room,h.large]
    have a := table ⟨t,by omega⟩ ⟨P,by omega⟩ ⟨p+q,by omega⟩ h.low h.pos lp
      (h.strict lp) u (h.normalized lp) (by dsimp;omega)
    dsimp only at a
    omega
  interval_cases t <;> omega
end Star
end E612.Odd.Discharge
