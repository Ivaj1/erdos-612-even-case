import ElmSix
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem midNine {T : Int} (ht : 54≤t)
    (hi : 17*T≤78*t+181)
    (lo : (54=t ∧ T=257) ∨ (55=t ∧ T=263) ∨ (56=t ∧ T=265) ∨ (57=t ∧ T=269) ∨ (58=t ∧ T=273) ∨ (59≤t ∧ 78*t+87≤17*T)) : valid 9 t 2 T := by
  simp only [valid]
  constructor
  all_goals simp +arith [bound,charge,rightSum,Int.max_def]
  all_goals try split
  all_goals try omega
  all_goals rcases lo with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩ <;> try omega
  all_goals rcases (show t=59 ∨ t=60 ∨ t=61 ∨ t=62 ∨ t=63 ∨ t=64 ∨ t=65 ∨ 66≤t by omega) with a|a|a|a|a|a|a|a <;> omega
end E612.Elm
