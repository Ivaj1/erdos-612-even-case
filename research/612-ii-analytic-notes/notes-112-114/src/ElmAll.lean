import ElmFiveFlat
import ElmFiveRise
import ElmFiveDown
import ElmFiveLast
import ElmSevenFlat
import ElmSevenBend
import ElmEight
import ElmNine
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

theorem five (ht : 22≤t) : Seed 5 t := by
  by_cases b : t*14%9=3
  · exact fiverise ht b
  by_cases c : t*14%9=7
  · exact fivelast ht c
  by_cases d : 4≤t*14%9 ∧ t*14%9≤6
  · exact fivedown ht (by omega)
  exact fiveflat ht (by omega)

theorem seven (ht : 36≤t) : Seed 7 t := by
  by_cases b : 3≤t*20%13 ∧ t*20%13≤7
  · exact sevenbend ht (by omega)
  exact sevenflat ht (by omega)

def Range (r t : Int) :=
  (r=5 ∧ 22≤t) ∨ (r=6 ∧ 30≤t) ∨ (r=7 ∧ 36≤t) ∨
  (r=8 ∧ 46≤t) ∨ (r=9 ∧ 54≤t)

theorem starts (h : Range r t) : Seed r t := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact five h
  · exact six h
  · exact seven h
  · exact eight h
  · exact nine h

theorem family (h : Range r t) : UnitWord r t := (starts h).unit

theorem negative (h : Range r t) : Counter r t := counter (family h)
end E612.Elm
