import ElmSix
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem midEight {T : Int} (ht : 46≤t)
    (hi : 15*T≤69*t+144)
    (lo : (46=t ∧ T=220) ∨ (47=t ∧ T=225) ∨ (48=t ∧ T=228) ∨ (49=t ∧ T=235) ∨ (50≤t ∧ 69*t+60≤15*T)) : valid 8 t 2 T := by
  simp only [valid]
  constructor
  all_goals simp +arith [bound,charge,rightSum,Int.max_def]
  all_goals try split
  all_goals try omega
  all_goals rcases lo with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩ <;> try omega
  all_goals rcases (show t=50 ∨ t=51 ∨ t=52 ∨ t=53 ∨ t=54 ∨ t=55 ∨ t=56 ∨ 57≤t by omega) with a|a|a|a|a|a|a|a <;> omega
end E612.Elm
