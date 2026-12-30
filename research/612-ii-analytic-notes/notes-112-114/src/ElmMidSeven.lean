import ElmSix
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem midSeven {T : Int} (ht : 36≤t)
    (hi : 13*T≤60*t+137)
    (lo : (36=t ∧ T=174) ∨ (37=t ∧ T=179) ∨ (38=t ∧ T=184) ∨ (39=t ∧ T=189) ∨ (40=t ∧ T=190) ∨ (41=t ∧ T=199) ∨ (42≤t ∧ 60*t+67≤13*T)) : valid 7 t 2 T := by
  simp only [valid]
  constructor
  all_goals simp +arith [bound,charge,rightSum,Int.max_def]
  all_goals try split
  all_goals try omega
  all_goals rcases lo with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩ <;> omega
end E612.Elm
