import CoastWords
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} 

theorem touch11 (h : 3≤k) :
    Jump (7*k+1) (5*k+7) (85*k+17) (99*k+11) (5*k+1) (85*k+7) 17 11 1 ∧
    seven (7*k+1) (5*k+7) (85*k+17) (99*k+11) (5*k+1) (85*k+7) := by
  have s : Jump (7*k+1) (5*k+7) (85*k+17) (99*k+11) (5*k+1) (85*k+7) 17 11 1 := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩
    all_goals try unfold full
    all_goals omega
  exact ⟨s,realize (m:=5*k+1) s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)⟩

theorem touch12 (h : 4≤k) :
    Jump (5*k-1) (3*k+4) (48*k) (84*k-24) (3*k) (48*k-11) 16 12 1 ∧
    seven (5*k-1) (3*k+4) (48*k) (84*k-24) (3*k) (48*k-11) := by
  have s : Jump (5*k-1) (3*k+4) (48*k) (84*k-24) (3*k) (48*k-11) 16 12 1 := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩
    all_goals try unfold full
    all_goals omega
  exact ⟨s,realize (m:=3*k) s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)⟩

theorem touch13 (h : 7≤k) :
    Jump (3*k-4) (k+2) (15*k) (65*k-104) (k) (15*k-12) 15 13 1 ∧
    seven (3*k-4) (k+2) (15*k) (65*k-104) (k) (15*k-12) := by
  have s : Jump (3*k-4) (k+2) (15*k) (65*k-104) (k) (15*k-12) 15 13 1 := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩
    all_goals try unfold full
    all_goals omega
  exact ⟨s,realize (m:=k) s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)⟩

theorem touch14 (h : 16≤k) :
    Jump (k) (1) (14) (27*k-10) (1) (1) 14 14 1 ∧
    seven (k) (1) (14) (27*k-10) (1) (1) := by
  have s : Jump (k) (1) (14) (27*k-10) (1) (1) 14 14 1 := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩
    all_goals try unfold full
    all_goals omega
  exact ⟨s,realize (m:=1) s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)⟩
end E612.Coast
