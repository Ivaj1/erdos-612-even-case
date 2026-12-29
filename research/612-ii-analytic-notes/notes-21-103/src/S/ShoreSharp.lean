import ShoreNormal
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

theorem edge13 :
    Step 17 71 87 300 76 81 8 13 7 ∧
    Bank.near 17 87 300 8 13 ∧ Bank.near 17 76 300 7 13 ∧
    fit 17 13 87 76 8 ∧ fit 17 13 76 87 7 ∧
    ¬Window 17 71 87 300 76 81 8 13 7 := by
  refine ⟨?_,⟨11,by decide,by decide,by decide,by decide⟩,
    ⟨11,by decide,by decide,by decide,by decide⟩,?_,?_,?_⟩
  · constructor <;> try unfold sector
    all_goals decide
  · unfold fit;decide
  · unfold fit;decide
  intro s
  obtain ⟨j,a,b,c,d⟩:=s.b
  omega

theorem capExact (s : Window r L x y z R p q w) (h : p+q+w≤27) :
    max (cl x p) (cl z w) ≤ r-1 ∧ x+z≤13*(r-1) := by
  have a:=lowTotal s.toStep h
  have g:=peak (own s) (own (invert s)) s.hx s.hz
  have m : max (cl x p) (cl z w)≤r-1 := by
    by_cases b : r≤max (cl x p) (cl z w)
    · have :=Int.mul_le_mul_of_nonneg_left b (show 0≤q-p-w by omega)
      have :=Int.mul_nonneg (show 0≤27-q-p-w by omega) (show 0≤r by have :=s.hr;omega)
      unfold H at g;grind
    omega
  have := Int.mul_le_mul_of_nonneg_right (show cl x p≤r-1 by omega)
      (show 0≤p by have :=s.hp;omega)
  have := Int.mul_le_mul_of_nonneg_right (show cl z w≤r-1 by omega)
      (show 0≤w by have :=s.hw;omega)
  have :=Int.mul_le_mul_of_nonneg_left (show p+w≤13 by omega) (show 0≤r-1 by have :=s.hr;omega)
  have :=(bounds s.hx s.hp).2.2;have :=(bounds s.hz s.hw).2.2
  exact ⟨m,by grind⟩
end E612.Shore
