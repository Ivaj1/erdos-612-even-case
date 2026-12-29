import CoralRun
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem line0 (s : guards k e) :
    strip (165*k+e) (2222*k+14*e-3) (11*k-e-3) 13 14 1 (24*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=2222*k+14*e-3-i*(14-1)
  let B:=11*k-e-3+i*(14-13)
  let Z:=B+(14-13)
  let Y:=27*(165*k+e)-9+14-X-Z
  refine ⟨by omega,⟨?_,⟨(X+12)/13,?_⟩,⟨(Y+13)/14,?_⟩,⟨(Z+0)/1,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega

theorem line2 (s : guards k e) :
    strip (165*k+e) (1104*k+e-3) (159*k+e-3) 11 14 2 (10*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=1104*k+e-3-i*(14-2)
  let B:=159*k+e-3+i*(14-11)
  let Z:=B+(14-11)
  let Y:=27*(165*k+e)-9+14-X-Z
  refine ⟨by omega,⟨?_,⟨(X+10)/11,?_⟩,⟨(Y+13)/14,?_⟩,⟨(Z+1)/2,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega

theorem line3 (s : guards k e) :
    strip (165*k+e) (984*k+e-3) (189*k+e-3) 8 16 2 (5*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=984*k+e-3-i*(16-2)
  let B:=189*k+e-3+i*(16-8)
  let Z:=B+(16-8)
  let Y:=27*(165*k+e)-9+16-X-Z
  refine ⟨by omega,⟨?_,⟨(X+7)/8,?_⟩,⟨(Y+15)/16,?_⟩,⟨(Z+1)/2,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega
end E612.Coral
