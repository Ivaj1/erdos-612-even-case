import Odd.StripFront
import Odd.StripCycle

/-! Scale a block price at every integer rank in its interval. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {a b r d : ℕ} {G : ℕ → ℕ → ℚ}

def liftPrice (G : ℕ → ℕ → ℚ) (r x L : ℕ) :=
  2*((r:ℚ)+1)*r*G x L

variable (s : Block a b G) (ha : 193 ≤ a) (l : a≤r) (u : r≤b) (hd : d=9*(3*r-1))
include s ha l hd

theorem Block.sizeAt (x L : ℕ) : |liftPrice G r x L| ≤ reserve r (reach r d x L) := by
  have ar : (a:ℚ) ≤ r := by exact_mod_cast l
  have ad : (degree a:ℚ) ≤ d := by exact_mod_cast (show degree a ≤ d by unfold degree;omega)
  have f : reach a (degree a) x L ≤ reach r d x L := by
    unfold reach
    exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))
  have b := (s.size x L).trans (max_le_max le_rfl (sub_le_sub_right f 17))
  unfold liftPrice reserve
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℚ)+1)*r)]
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((r:ℚ)+1)*r)]

include u
theorem Block.valid : Valid r d (liftPrice G r) := by
  refine ⟨le_trans ha l,hd,s.sizeAt ha l hd,?_⟩
  intro L x y z R p q w run
  have t := s.pay ha l u (show Path r d L x y z R p q w from ⟨run,le_trans ha l,hd⟩)
  unfold Paid at t
  have ar : (a:ℚ) ≤ r := by exact_mod_cast l
  have f : (q:ℚ) ≤ ((q-9:ℕ):ℚ)+9 := by exact_mod_cast (show q ≤ q-9+9 by omega)
  have pos : (0:ℚ) < a := by exact_mod_cast (show 0<a by omega)
  have k : 0 ≤ (p:ℚ)+q+w-27-(G R z-G x L) := by
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [t,Nat.cast_nonneg (α:=ℚ) (q-9)]
  have e : (r:ℚ)*(G R z-G x L) ≤ cost r 9 p q w := by
    unfold cost
    push_cast
    linarith only [f,t,mul_le_mul_of_nonneg_right ar k]
  unfold liftPrice
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2*((r:ℚ)+1) by positivity)]

theorem Block.claim : Claim r d := Strip.claim (s.valid ha l u hd)
end E612.Odd.Cross.Strip
