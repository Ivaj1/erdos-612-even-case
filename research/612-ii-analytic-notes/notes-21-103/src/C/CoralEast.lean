import CoralRun
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem line4 (s : guards k e) :
    strip (165*k+e) (914*k+e-3) (229*k+e-3) 10 14 3 (9*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=914*k+e-3-i*(14-3)
  let B:=229*k+e-3+i*(14-10)
  let Z:=B+(14-10)
  let Y:=27*(165*k+e)-9+14-X-Z
  refine ⟨by omega,⟨?_,⟨(X+9)/10,?_⟩,⟨(Y+13)/14,?_⟩,⟨(Z+2)/3,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega

theorem line5 (s : guards k e) :
    strip (165*k+e) (815*k+e-3) (265*k+e-3) 7 16 3 (9*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=815*k+e-3-i*(16-3)
  let B:=265*k+e-3+i*(16-7)
  let Z:=B+(16-7)
  let Y:=27*(165*k+e)-9+16-X-Z
  refine ⟨by omega,⟨?_,⟨(X+6)/7,?_⟩,⟨(Y+15)/16,?_⟩,⟨(Z+2)/3,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega

theorem line6 (s : guards k e) :
    strip (165*k+e) (698*k+e-3) (346*k+e-3) 6 16 4 (11*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=698*k+e-3-i*(16-4)
  let B:=346*k+e-3+i*(16-6)
  let Z:=B+(16-6)
  let Y:=27*(165*k+e)-9+16-X-Z
  refine ⟨by omega,⟨?_,⟨(X+5)/6,?_⟩,⟨(Y+15)/16,?_⟩,⟨(Z+3)/4,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega

theorem line7 (s : guards k e) :
    strip (165*k+e) (566*k+e-3) (456*k+e-3) 5 16 5 (5*k) := by
  unfold guards at s
  refine ⟨by omega,by omega,?_⟩
  intro i l u
  let X:=566*k+e-3-i*(16-5)
  let B:=456*k+e-3+i*(16-5)
  let Z:=B+(16-5)
  let Y:=27*(165*k+e)-9+16-X-Z
  refine ⟨by omega,⟨?_,⟨(X+4)/5,?_⟩,⟨(Y+15)/16,?_⟩,⟨(Z+4)/5,?_⟩⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · unfold X;omega
  · unfold HalfCore.Contact Y Z B X;omega
  unfold Z B;omega
end E612.Coral
