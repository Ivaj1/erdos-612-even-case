import HexCurve
namespace E612.Hex
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem slope (hr : 16≤r) (h : B≤A) (l : 1≤B)
    (k : B≤2*r-4 ∨ 5*B≤12*r-55) (m : 20≤r ∨ A≤4*r-6) (c : 4*A≤16*r-20) (f : 5*(A+B)≤24*r-60)
    (v : B≤2*r-8 ∨ 5*(A+B)≤24*r-70)
    (g : 6*A-5*B≤20*r+5 ∨ 2*A-3*B≤6*r) :
    curve r A-curve r B≤plane r A B := by
  unfold curve plane;split
  · have i : B≤2*r-8 ∨ A+B≤5*r-18 := by omega
    have j : A+B≤5*r-16 := by omega
    unfold firstCurve;omega
  unfold lastCurve;omega
end E612.Hex
