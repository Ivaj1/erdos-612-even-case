import ElmEnds
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem mid {T : Int} (ht : 30≤t)
    (hi : 11*T≤51*t+65)
    (lo : (30≤t ∧ t≤32 ∧ T=5*t-6) ∨ ((33≤t ∧ t≤36 ∧ T=5*t-8) ∨ (37≤t ∧ 51*t+38≤11*T))) : valid 6 t 2 T := by
  simp only [valid]
  constructor
  all_goals simp +arith [bound,charge,rightSum,Int.max_def]
  all_goals try split
  all_goals try omega
  all_goals
    rcases lo with ⟨_,h,e⟩|⟨d,z,x⟩|⟨d,z⟩
    · rcases (show t=30 ∨ t=31 ∨ t=32 by omega) with a|a|a <;> omega
    · rcases (show t=33 ∨ t=34 ∨ t=35 ∨ t=36 by omega) with a|a|a|a <;> omega
    · omega
end E612.Elm
