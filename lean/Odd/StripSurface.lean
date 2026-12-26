import Odd.StripCycle
import Odd.StripTrace
import Odd.CrossSurface

/-! Continuation through a clipped strip of nonlight edges. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {r d : ℕ} {P : ℚ → ℚ → ℚ}
variable (s : Surface P) (hr : 1600 ≤ r) (hd : d=9*(3*r-1))
include s hr hd

theorem size (x L : ℕ) : |price P r x L| ≤ reserve r (reach r d x L) := by
  have rr : 1600 ≤ (r:ℚ) := by exact_mod_cast hr
  have nz : 0 < scale r := by unfold scale;linarith
  have eq : (d:ℚ)+9=27*r := by exact_mod_cast (show d+9=27*r by omega)
  have jump : 8*scale r*|P (x/scale r) (L/scale r)| ≤ max 0 (reach r d x L-17) := by
    by_cases zero : P (x/scale r) (L/scale r) = 0
    · rw [zero,abs_zero,mul_zero];exact le_max_left _ _
    obtain ⟨a,b,c⟩ := s.bound (by positivity) (by positivity) zero
    have e := mul_le_mul_of_nonneg_left a nz.le
    have f := mul_le_mul_of_nonneg_left b nz.le
    have g := mul_le_mul_of_nonneg_left c nz.le
    have x₁ : scale r*((x:ℚ)/scale r)=x := by field_simp
    have z₁ : scale r*((L:ℚ)/scale r)=L := by field_simp
    apply le_trans _ (le_max_right _ _)
    rw [le_sub_iff_add_le,reach,le_min_iff,le_min_iff]
    have h : scale r = (r:ℚ)-1/3 := rfl
    exact ⟨by linarith only [e,x₁,z₁,h,rr],by linarith only [f,x₁,z₁,h,rr,eq],
      by linarith only [g,x₁,z₁,h,rr,eq]⟩
  unfold price reserve
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*(r*scale r))]
  linarith only [mul_le_mul_of_nonneg_left jump (show 0 ≤ ((r:ℚ)+1)*r by positivity)]

theorem valid : Valid r d (price P r) := by
  refine ⟨by omega,hd,size s hr hd,?_⟩
  intro L x y z R p q w run
  have rr : 1600 ≤ (r:ℚ) := by exact_mod_cast hr
  have nz : 0 < scale r := by unfold scale;linarith
  have h : Path r d L x y z R p q w := ⟨run,by omega,hd⟩
  have step := h.along hr (s.trace (by positivity) (by positivity) (by positivity) (by positivity))
  simp only [point,arc,sub_self,sub_zero,zero_mul,zero_add,one_mul,add_zero] at step
  unfold price
  linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*((r:ℚ)+1) by positivity)]

theorem nine : Claim r d := claim (valid s hr hd)
end E612.Odd.Cross.Strip
