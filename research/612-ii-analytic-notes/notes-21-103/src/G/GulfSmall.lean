import GulfShort
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

set_option maxRecDepth 5200
theorem r4 (h : 103≤t) : option 4 t 3 3 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r5 (h : 103≤t) : option 5 t 3 4 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r6 (h : 103≤t) : option 6 t 3 4 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r7 (h : 103≤t) : option 7 t 4 4 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r8 (h : 103≤t) : option 8 t 4 4 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r9 (h : 103≤t) : option 9 t 4 5 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r10 (h : 103≤t) : option 10 t 4 5 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r11 (h : 103≤t) : option 11 t 4 5 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r12 (h : 103≤t) : option 12 t 5 5 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r13 (h : 103≤t) : option 13 t 5 6 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals first | omega | (
    let y := 2*((38*t+23)/25)-3*t
    have e : y≤3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ 7≤y := by omega
    unfold y at e
    rcases e with e|e|e|e|e <;> first | omega | by_cases u : 110≤t <;> first | omega | by_cases g : 32≤(38*t+149)/130 <;> omega)

theorem r14 (h : 103≤t) : option 14 t 5 6 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals omega

theorem r15 (h : 103≤t) : option 15 t 5 6 := by
  unfold option Cap
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals first | omega | (
    let y := 2*((44*t+27)/29)-3*t
    have e : y≤3 ∨ y=4 ∨ y=5 ∨ 6≤y := by omega
    unfold y at e
    rcases e with e|e|e|e <;> omega)

theorem small (hr : 4≤r) (h : r≤15) (ht : 103≤t) : Counter r t := by
  by_cases e : r=4
  · subst r; exact short (by omega) (by omega) (r4 ht)
  by_cases e : r=5
  · subst r; exact short (by omega) (by omega) (r5 ht)
  by_cases e : r=6
  · subst r; exact short (by omega) (by omega) (r6 ht)
  by_cases e : r=7
  · subst r; exact short (by omega) (by omega) (r7 ht)
  by_cases e : r=8
  · subst r; exact short (by omega) (by omega) (r8 ht)
  by_cases e : r=9
  · subst r; exact short (by omega) (by omega) (r9 ht)
  by_cases e : r=10
  · subst r; exact short (by omega) (by omega) (r10 ht)
  by_cases e : r=11
  · subst r; exact short (by omega) (by omega) (r11 ht)
  by_cases e : r=12
  · subst r; exact short (by omega) (by omega) (r12 ht)
  by_cases e : r=13
  · subst r; exact short (by omega) (by omega) (r13 ht)
  by_cases e : r=14
  · subst r; exact short (by omega) (by omega) (r14 ht)
  by_cases e : r=15
  · subst r; exact short (by omega) (by omega) (r15 ht)
  omega
end E612.Gulf
