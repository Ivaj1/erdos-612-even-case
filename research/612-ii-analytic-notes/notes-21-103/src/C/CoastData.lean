import MidNo
namespace E612.Coast
open Mid Seams Loop Mixed
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} {P : Price}

def band (r k c : Int) : Prop :=
  1≤k ∧ 10000*k≤r ∧ r≤10010*k ∧ 25*c≤27*(r-10000*k)-13 ∧
    27*(r-10000*k)-13<25*c+25

theorem existsBand (hr : 10000000≤r) : ∃ k c, band r k c := by
  refine ⟨r/10000,(27*(r-10000*(r/10000))-13)/25,?_⟩
  unfold band; omega

theorem adjust (h : band r k c) : -1≤c ∧ c≤11*k := by
  unfold band at h;omega

theorem shore (h : band r k c) : 1≤131609*k+12*c ∧ 1≤6782*k+c ∧
    full r (131609*k+12*c) (6782*k+c) ∧
    arm r (131609*k+12*c) (6782*k+c)≤0 := by
  unfold band at h
  refine ⟨by omega,by omega,by unfold full;omega,?_⟩
  have u : room2 r (131609*k+12*c) (6782*k+c)≤28 := by unfold room2;omega
  unfold arm reserve
  rw [show max 0 (room2 r (131609*k+12*c) (6782*k+c)-30)=0 by omega, Int.mul_zero]
  omega
end E612.Coast
