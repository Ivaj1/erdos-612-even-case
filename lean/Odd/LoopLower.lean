import Odd.LoopPressure

/-! Two lower bounds for the signed sum. Integrality controls the amount
of movement. A square completion also controls the number of steps. -/
namespace E612.Odd.Flux
open Scalar Finset
variable {r t d n : ℕ} {a u : ℕ → ℕ}
set_option maxHeartbeats 2400000

theorem whole (t : ℕ) (u : ℕ → ℕ) (i) :
    (neg t u i:ℚ)+pos t u i ≤ ((u i:ℚ)-t)^2 := by
  rw [vel]
  rcases le_total (u i) t with h | h
  · rw [show pos t u i=0 from Nat.sub_eq_zero_of_le h]
    have small : neg t u i ≤ (neg t u i)^2 := Nat.le_self_pow (by decide) _
    have : (neg t u i:ℚ) ≤ (neg t u i:ℚ)^2 := by exact_mod_cast small
    simpa using this
  rw [show neg t u i=0 from Nat.sub_eq_zero_of_le h]
  have small : pos t u i ≤ (pos t u i)^2 := Nat.le_self_pow (by decide) _
  have : (pos t u i:ℚ) ≤ (pos t u i:ℚ)^2 := by exact_mod_cast small
  simpa using this

theorem travel (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) :
    2*cost r t*mass t n u < 3*area r t n a u := by
  have sq : speed t n a u ≤ ∑ i ∈ range n, drift t a u i := by
    unfold speed
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (whole t u i) (qp _ _ _)
  have ge : (t:ℚ) ≤ 3*(t:ℚ)^2 := by
    have hh : 2 ≤ (t:ℚ) := by exact_mod_cast ht
    nlinarith
  rw [energy h hr hd]
  linarith only [pressure h hr ht hd bad,sq,mul_le_mul_of_nonneg_right ge (joint_gap h),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) (sd bad).le]

theorem tangent (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) {c : ℚ} (hc : 0 < c) :
    4*c*cost r t*mass t n u < 3*area r t n a u+3*c^2*r*n := by
  have sq (i) : 2*c*(q a u i*neg t u i + q a u i*pos t u i) ≤
      drift t a u i+c^2*(r:ℚ)-c^2*gap r a u i := by
    change _ ≤ drift t a u i+c^2*(r:ℚ)-c^2*((r:ℚ)-q a u i)
    unfold drift
    have e : ((u i:ℚ)-t)^2 = ((neg t u i:ℚ)+pos t u i)^2 := by
      rw [vel]
      rcases le_total (u i) t with k|k
      · rw [show pos t u i=0 from Nat.sub_eq_zero_of_le k];ring
      · rw [show neg t u i=0 from Nat.sub_eq_zero_of_le k];ring
    rw [e]
    linarith only [mul_nonneg (qp a u i) (sq_nonneg (c-((neg t u i:ℚ)+pos t u i)))]
  have totals := sum_le_sum (s:=range n) fun i _ => sq i
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum] at totals
  have ge : 2*c*(t:ℚ) ≤ 3*c^2+3*(t:ℚ)^2 := by nlinarith [sq_nonneg (c-t)]
  rw [energy h hr hd]
  have pay := mul_lt_mul_of_pos_left (pressure h hr ht hd bad) hc
  unfold speed at pay
  linarith only [totals,pay,mul_le_mul_of_nonneg_right ge (joint_gap h),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) (sd bad).le]

end E612.Odd.Flux
