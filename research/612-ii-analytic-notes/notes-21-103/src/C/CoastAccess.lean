import CoastData
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} {P : Price}

theorem row1 (h : band r k c) :
    run r 1 14 13 1 (3302*k+c) (131609*k+12*c) (6782*k+c) (91985*k) (3480*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row2 (h : band r k c) :
    run r 1 11 15 1 (260*k) (91985*k) (3480*k) (88345*k) (4520*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row3 (h : band r k c) :
    run r 1 14 13 1 (235*k) (88345*k) (4520*k) (85525*k) (4285*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row4 (h : band r k c) :
    run r 1 12 14 1 (1003*k) (85525*k) (4285*k) (72486*k) (6291*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row5 (h : band r k c) :
    run r 1 10 15 1 (170*k) (72486*k) (6291*k) (70106*k) (7141*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

end E612.Coast
