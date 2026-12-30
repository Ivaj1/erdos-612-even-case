import ElmSix
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem midFive {T : Int} (ht : 22≤t) (a : 1≤h ∧ h≤2)
    (hi : 9*T≤42*t+57)
    (lo : (t=22 ∧ T=109 ∧ h=2) ∨ (23≤t ∧ t≤24 ∧ T=5*t-2 ∧ h=2) ∨
      (25≤t ∧ t≤29 ∧ T=5*t-4 ∧ (t=25 → h=2)) ∨ (t=30 ∧ T=144) ∨
      (31≤t ∧ t≤33 ∧ 5*t-5≤T ∧ h=2) ∨ (t=34 ∧ T=163 ∧ h=2) ∨
      (35≤t ∧ 42*t+36≤9*T)) : valid 5 t h T := by
  simp only [valid]
  constructor
  all_goals simp +arith [bound,charge,rightSum,Int.max_def]
  all_goals try split
  all_goals try omega
  all_goals
    rcases lo with s|s|s|s|s|s|s
    all_goals try omega
    all_goals
      by_cases big : 35≤t
      · rcases (show T%6=0 ∨ T%6=1 ∨ T%6=2 ∨ T%6=3 ∨ T%6=4 ∨ T%6=5 by omega)
          with rem|rem|rem|rem|rem|rem
        all_goals
          have e1 : T/2=3*(T/6)+T%6/2 := by apply floorAt (by decide) <;> omega
          have e2 : (T/2+2)/3=T/6+(T%6/2+2)/3 := by apply floorAt (by decide) <;> omega
          have e3 : (T + -1 * (T / 2) + 2)/3=T/6+((T%6-T%6/2)+2)/3 := by apply floorAt (by decide) <;> omega
          rcases (show t=35 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=39 ∨ t=40 ∨ 41≤t by omega)
            with q|q|q|q|q|q|q <;> omega
      rcases (show t=23 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=29 ∨ t=31 ∨ t=32 ∨ t=33 by omega)
        with a|a|a|a|a|a|a|a|a|a <;> omega
end E612.Elm
