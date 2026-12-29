import CoastAccess
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} {P : Price}

theorem row7 (h : band r k c) :
    run r 1 10 15 1 (618*k) (58206*k) (1*k) (49554*k) (3091*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row8 (h : band r k c) :
    run r 1 9 15 1 (46*k) (49554*k) (3091*k) (48910*k) (3367*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row9 (h : band r k c) :
    run r 1 11 14 1 (287*k) (48910*k) (3367*k) (45179*k) (4228*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row10 (h : band r k c) :
    run r 1 9 15 1 (162*k) (45179*k) (4228*k) (42911*k) (5200*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row11 (h : band r k c) :
    run r 1 7 16 1 (98*k) (42911*k) (5200*k) (41441*k) (6082*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row12 (h : band r k c) :
    run r 1 6 17 1 (32*k) (41441*k) (6082*k) (40929*k) (6434*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row13 (h : band r k c) :
    run r 1 8 15 2 (412*k) (40929*k) (6434*k) (35573*k) (9318*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

end E612.Coast
