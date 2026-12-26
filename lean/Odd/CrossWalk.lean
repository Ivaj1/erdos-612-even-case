import Odd.CrossScale

/-! A same-rank obstruction to stopping a price at light edges.
All 26 runs work at every positive multiple of 5000.
This tests the price method. It does not exhibit a deficient word. -/
namespace E612.Odd.Cross.Limit
set_option maxHeartbeats 6000000

local macro "check_segment" : tactic =>
  `(tactic| (
    intro m hm
    dsimp only [Inside]
    push_cast
    refine ⟨by omega,by omega,?_⟩
    intro i lo hi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals norm_num
    all_goals omega))

private theorem run0 : Segment 63659 3841 60425 2959 294 15 12 1 := by check_segment

private theorem run1 : Segment 60425 2959 45977 1755 1204 14 13 1 := by check_segment

private theorem run2 : Segment 45977 1755 44311 2231 119 11 15 1 := by check_segment

private theorem run3 : Segment 44311 2231 42031 2041 190 14 13 1 := by check_segment

private theorem run4 : Segment 42031 2041 37637 2717 338 12 14 1 := by check_segment

private theorem run5 : Segment 37637 2717 35261 2519 198 14 13 1 := by check_segment

private theorem run6 : Segment 35261 2519 35249 2517 1 15 13 1 := by check_segment

private theorem run7 : Segment 35249 2517 32740 2903 193 12 14 1 := by check_segment

private theorem run8 : Segment 32740 2903 31564 3323 84 10 15 1 := by check_segment

private theorem run9 : Segment 31564 3323 30949 3610 41 9 16 1 := by check_segment

private theorem run10 : Segment 30949 3610 28705 4171 187 11 14 2 := by check_segment

private theorem run11 : Segment 28705 4171 24571 6079 318 9 15 2 := by check_segment

private theorem run12 : Segment 24571 6079 24277 6247 21 8 16 2 := by check_segment

private theorem run13 : Segment 24277 6247 23283 6886 71 7 16 2 := by check_segment

private theorem run14 : Segment 23283 6886 22935 7089 29 8 15 3 := by check_segment

private theorem run15 : Segment 22935 7089 22275 7573 44 6 17 2 := by check_segment

private theorem run16 : Segment 22275 7573 20583 8560 141 8 15 3 := by check_segment

private theorem run17 : Segment 20583 8560 20235 8792 29 7 15 3 := by check_segment

private theorem run18 : Segment 20235 8792 18610 10042 125 6 16 3 := by check_segment

private theorem run19 : Segment 18610 10042 17378 11098 88 5 17 3 := by check_segment

private theorem run20 : Segment 17378 11098 16828 11548 50 6 15 4 := by check_segment

private theorem run21 : Segment 16828 11548 16668 11692 16 6 15 5 := by check_segment

private theorem run22 : Segment 16668 11692 14952 13265 143 5 16 4 := by check_segment

private theorem run23 : Segment 14952 13265 14862 13346 9 6 15 5 := by check_segment

private theorem run24 : Segment 14862 13346 14394 13814 36 4 17 4 := by check_segment

private theorem run25 : Segment 14394 13814 14104 14104 29 5 15 5 := by check_segment

variable {m : ℕ} {F : ℕ → ℕ → ℚ} (hm : 0 < m) (test : Test (rank m) (degree m) F)
include hm test

theorem obstruction :
    4*((rank m:ℚ)+1)*m*(rank m+19939:ℚ) ≤ diff F (cut m 63659) (cut m 3841) := by
  have terminal : diff F (cut m 14104) (cut m 14104)=0 := sub_self _
  have chain := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (track hm test run0)
    (track hm test run1))
    (track hm test run2))
    (track hm test run3))
    (track hm test run4))
    (track hm test run5))
    (track hm test run6))
    (track hm test run7))
    (track hm test run8))
    (track hm test run9))
    (track hm test run10))
    (track hm test run11))
    (track hm test run12))
    (track hm test run13))
    (track hm test run14))
    (track hm test run15))
    (track hm test run16))
    (track hm test run17))
    (track hm test run18))
    (track hm test run19))
    (track hm test run20))
    (track hm test run21))
    (track hm test run22))
    (track hm test run23))
    (track hm test run24))
    (track hm test run25))
  rw [terminal] at chain
  unfold cost at chain
  push_cast at chain ⊢
  linarith only [chain]

omit test in
theorem no_price (v : Valid (rank m) 9 (degree m) F) : False := by
  have bad := obstruction hm (F:=F) (fun run _ => v.move run)
  have zero (x z : ℕ) (e : degree m ≤ 2*(x+z)+120) : F x z = 0 := by
    have q : (degree m:ℚ) ≤ 2*((x:ℚ)+z)+120 := by exact_mod_cast e
    have hit := v.size x z
    unfold room allowance at hit
    rw [max_eq_left (by linarith),mul_zero] at hit
    simpa using hit
  unfold diff at bad
  rw [zero (cut m 63659) (cut m 3841) (by unfold degree rank cut;omega),
    zero (cut m 3841) (cut m 63659) (by unfold degree rank cut;omega),sub_zero] at bad
  exact bad.not_gt (by positivity)

end E612.Odd.Cross.Limit
