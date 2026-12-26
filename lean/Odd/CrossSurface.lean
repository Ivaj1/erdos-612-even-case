import Odd.CrossTrace
import Odd.CrossCycle

/-! Normalization and transfer to the five-width word and the graph.
The certificate hypothesis is independent of the rank. -/
namespace E612.Odd.Cross
set_option maxHeartbeats 3200000
variable {r d : ℕ} {P : ℚ → ℚ → ℚ}

def price (P : ℚ → ℚ → ℚ) (r x L : ℕ) :=
  2*((r:ℚ)+1)*(r*scale r)*P (x/scale r) (L/scale r)

variable (s : Surface P) (hr : 193 ≤ r) (hd : d=8*(3*r-1))
include s hr hd

theorem size (x L : ℕ) : |price P r x L| ≤ room r d x L := by
  have rr : 193 ≤ (r:ℚ) := by exact_mod_cast hr
  have nz : 0 < scale r := by unfold scale;linarith
  have eq : (d:ℚ)+8=24*r := by exact_mod_cast (show d+8=24*r by omega)
  have bd := s.bound (show 0 ≤ (x:ℚ)/scale r by positivity) (show 0 ≤ (L:ℚ)/scale r by positivity)
  have jump : 8*scale r*|P (x/scale r) (L/scale r)| ≤ max 0 ((d:ℚ)/2-x-L-60) := by
    have e := mul_le_mul_of_nonneg_left bd nz.le
    rw [mul_max_of_nonneg _ _ nz.le,mul_zero] at e
    rw [mul_comm 8 (scale r),mul_assoc]
    apply e.trans
    apply max_le_max le_rfl
    have a : scale r*(292/25-(x:ℚ)/scale r-L/scale r)=292/25*scale r-x-L := by field_simp
    rw [a]
    unfold scale;linarith
  unfold price room allowance
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*(r*scale r))]
  linarith only [mul_le_mul_of_nonneg_left jump (show 0 ≤ ((r:ℚ)+1)*r by positivity)]

theorem valid : Valid r 8 d (price P r) := by
  refine ⟨hr,Or.inl rfl,hd,size s hr hd,?_⟩
  intro L x y z R p q w run
  have rr : 193 ≤ (r:ℚ) := by exact_mod_cast hr
  have nz : 0 < scale r := by unfold scale;linarith
  have h : Eight r d L x y z R p q w := ⟨run,hr,hd⟩
  have step := h.along (s.trace (by positivity) (by positivity) (by positivity) (by positivity))
  simp only [point,arc,sub_self,sub_zero,zero_mul,zero_add,one_mul,add_zero] at step
  unfold price
  linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*((r:ℚ)+1) by positivity)]

theorem eight : Claim r d := claim (valid s hr hd)
end E612.Odd.Cross
