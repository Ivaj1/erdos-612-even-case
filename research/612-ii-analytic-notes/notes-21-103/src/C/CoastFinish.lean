import CoastReturn
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} {P : Price}

theorem row14 (h : band r k c) :
    run r 2 6 16 2 (241*k) (35573*k) (9318*k) (32199*k) (11728*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row15 (h : band r k c) :
    run r 2 5 17 2 (134*k) (32199*k) (11728*k) (30189*k) (13336*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row16 (h : band r k c) :
    run r 2 7 15 3 (76*k) (30189*k) (13336*k) (29277*k) (13944*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row17 (h : band r k c) :
    run r 3 6 15 3 (71*k) (29277*k) (13944*k) (28425*k) (14583*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row18 (h : band r k c) :
    run r 3 5 16 3 (249*k) (28425*k) (14583*k) (25188*k) (17322*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row19 (h : band r k c) :
    run r 3 4 17 3 (77*k) (25188*k) (17322*k) (24110*k) (18323*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row20 (h : band r k c) :
    run r 3 5 15 4 (95*k) (24110*k) (18323*k) (23065*k) (19273*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem row21 (h : band r k c) :
    run r 4 4 16 4 (158*k) (23065*k) (19273*k) (21169*k) (21169*k) := by
  unfold band at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

end E612.Coast
