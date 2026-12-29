import MesaFinal
namespace E612.Mesa
open HalfCore
set_option maxHeartbeats 5500000
set_option maxRecDepth 2000

def bare (r x L : Int) := min (face r x L)
  (min (wall r x L) (max 0 (157080000*(x-L)+(3*r-1)*(8267368*(21*r-97-2*x-L)))))

theorem correction :
    Step 65 1 384 981 5 373 8 12 1 ∧
    Contact 65 1 384 981 385 8 12 48 ∧
    Contact 65 384 981 5 8 12 1 82 ∧
    Contact 65 981 5 373 12 1 378 5 ∧
    cost 65 8 12 1= -5 ∧
    tent 65 373 5 - tent 65 384 1= -2927578500 ∧
    bare 65 373 5 - bare 65 384 1=12087286822 := by
  constructor
  · constructor <;> try unfold lit
    all_goals decide +kernel
  unfold Contact
  decide +kernel

theorem neutral :
    Step 80 72 675 935 74 665 9 11 1 ∧
    Contact 80 72 675 935 747 9 11 75 ∧
    Contact 80 675 935 74 9 11 1 85 ∧
    Contact 80 935 74 665 11 1 739 74 ∧
    cost 80 9 11 1= -4 ∧
    tent 80 665 74 - tent 80 675 72= -1884960000 := by
  constructor
  · constructor <;> try unfold lit
    all_goals decide +kernel
  unfold Contact
  decide +kernel
end E612.Mesa
