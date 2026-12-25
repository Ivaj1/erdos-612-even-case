import Odd.PhaseCharge

/-! A centre above half the degree pays a strictly positive premium
under a different weighting. The proof only uses two pair bounds. -/
namespace E612.Odd.Discharge

set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem heavy_table : ∀ t : Fin 10, ∀ P : Fin 14, ∀ s : Fin 81,
    5 ≤ t.val → 0 < P.val → 2*P.val ≤ 3*t.val → P.val < s.val →
    3*t.val ≤ 4*P.val →
    34*P.val*(3*t.val-2*P.val) ≤
      17*(s.val-P.val)*(4*P.val-3*t.val)+(s.val-P.val)*(t.val-1)+2*P.val*(t.val-P.val) →
    9*t.val ≤ s.val+6*P.val := by
  decide +kernel

variable {r t B P x y p q d n : ℕ} {a u : ℕ → ℕ}

theorem Star.high (h : Star r t B P x y p q) (peak : 3*r*t+1 ≤ 2*B+t) :
    9*t ≤ p+q+6*P := by
  have := h.low;have := h.top;have := h.pos;have := h.first;have := h.last
  by_cases lp : 2*P ≤ 3*t
  · by_contra! bad
    have hr := h.rank
    have v : 3*t ≤ 4*P := by
      by_contra! no
      linarith only [Nat.mul_le_mul_left r (show 4*P+1 ≤ 3*t by omega),peak,h.room,hr,h.top]
    have b := h.strict lp
    refine bad.not_ge (heavy_table ⟨t,by omega⟩ ⟨P,by omega⟩ ⟨p+q,by omega⟩ h.low h.pos lp b v ?_)
    dsimp only
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
    have step := Nat.mul_le_mul_right (p+q-P) peak
    have high := Nat.mul_le_mul_left ((p+q-P)*(t-1)+2*P*(t-P)) hr
    have mass := congrArg (· * P) h.sum
    have both := h.star
    have add := Nat.mul_le_mul_left P (show t ≤ P+(t-P) by omega)
    zify [lp,b.le,v,show 1 ≤ t by omega] at step high mass both add ⊢
    linarith only [step,high,mass,both,add]
  omega

open Scalar

def value (a u : ℕ → ℕ) (i : ℕ) := u i + 5*a i

theorem heavy (b : Band r t d) (h : Word (2*r) d n a u)
    (i : ℕ) (peak : d < 2*a (i+2)) :
    5*d+9*t ≤ value a u (i+1)+value a u (i+2)+value a u (i+3) := by
  have s := center b h i (b.high peak)
  have := b.total
  have := s.high (by omega)
  have := s.sum
  unfold value
  omega

end E612.Odd.Discharge
