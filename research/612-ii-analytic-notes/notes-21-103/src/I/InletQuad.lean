import HarborCycle
namespace E612.Inlet
open Endpoint
set_option maxHeartbeats 7300000
set_option linter.unusedVariables false
variable {p q w X Y Z g h v e J a b K D C A U F P j t B L M : Rat}


theorem quad (q : Rat) (ca : 0<A) (d : F*F≤4*A*B*U) :
    0≤A*q*q+F*q+B*U := by
  have := sq (2*A*q+F)
  apply Rat.le_of_mul_le_mul_left (c:=A) _ ca
  grind


def coef (t a e L M : Rat) : Prop :=
  let U := 3*t/2+5*t*e/2
  let B := 3*t-t*e-M
  let D := -6*t+4+(2*t+4)*e+L+M
  let F := 3*t-(2+e)*U-B*e+D-a*(3*t-1)
  0≤B ∧ B≤27 ∧ F*F≤4*(2+2*e+e*e+a)*B*U

def Modes (t a : Rat) :=
  (t=7 ∧ a=2/5) ∨ (t=8 ∧ a=1/3) ∨ (t=9 ∧ a=2/7)

theorem coefficients (m : Modes t a) (he : 0≤e) (ee : 16*e≤1) :
    coef t a e 0 0 ∧ coef t a e (2/3-4*e) (2-4*e) := by
  have e1 := nn he (show 0≤1-16*e by grind)
  have e2 := nn he e1
  have e3 := nn he e2
  unfold coef;dsimp only
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind

theorem value (m : Modes t a) (he : 0≤e) (ee : 16*e≤1)
    (hq : 6≤q) (alt : 3*t≤P+q) (hj : j≤P)
    (yh : Y=q*(1+h)) (ye : Y=3*t/2+(j-t/2)*e)
    (ok : coef t a e L M) :
    a*(j-1)≤P+3*q-(2+e)*Y+(3*t-t*e-M)*(1+h)-6*t+4+(2*t+4)*e+L+M := by
  let B := 3*t-t*e-M
  obtain ⟨bl,bh,disc⟩ := ok
  have ll : 2/7≤a ∧ a≤2/5 := by rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have := sq e
  have z := quad q (by grind) disc
  have bp : 0≤B := bl
  have bn : B≤27 := bh
  have low : 0≤a*q+(2+e)*q*e-B*e := by
    have := nn (show 0≤a-2/7 by grind) (show 0≤q by grind)
    have := nn (show 0≤q-6 by grind) he
    have := nn (show 0≤27-B by grind) he
    have := nn (show 0≤q by grind) (sq e);grind
  have high : 0≤q-(a*q+(2+e)*q*e-B*e) := by
    have := nn he (show 0≤1-16*e by grind)
    have := nn bp he
    have := nn (show 0≤q by grind) (show 0≤1-a-(2+e)*e by grind)
    grind
  have := nn high (show 0≤P+q-3*t by grind)
  have := nn low (show 0≤P-j by grind)
  have := congrArg (fun u => u*B) yh
  have := congrArg (fun u => u*B) ye
  have := congrArg (fun u => (2+e)*q*u) ye
  apply Rat.le_of_mul_le_mul_left _ (show 0<q by grind)
  unfold B at *
  grind
end E612.Inlet
