import Odd.KeelFinish

namespace E612.Odd.Keel
set_option maxHeartbeats 4000000
#check @classification
#check @original
#print axioms E612.Odd.Fan.exact_reduction
#print axioms E612.Odd.Keel.completed
#print axioms E612.Odd.Keel.remaining_graphs
#print axioms E612.Odd.Keel.rank_count
#print axioms E612.Odd.Keel.classification
#print axioms E612.Odd.Keel.explicit_iff
#print axioms E612.Odd.Keel.original

theorem test46_8 : Eventual 46 1096 := by
  rw [classification 46 8 1096 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test46_8

theorem test85_8 : Eventual 85 2032 := by
  rw [classification 85 8 2032 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test85_8

theorem test42_9 : Eventual 42 1125 := by
  rw [classification 42 9 1125 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test42_9

theorem test192_9 : Eventual 192 5175 := by
  rw [classification 192 9 5175 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test192_9

theorem test208_9 : Eventual 208 5607 := by
  rw [classification 208 9 5607 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test208_9

theorem test455_9 : Eventual 455 12276 := by
  rw [classification 455 9 12276 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test455_9

theorem test10_10 : ¬Eventual 10 290 := by
  rw [classification 10 10 290 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test10_10

theorem test10_11 : Eventual 10 319 := by
  rw [classification 10 11 319 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test10_11

theorem test11_10 : ¬Eventual 11 320 := by
  rw [classification 11 10 320 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test11_10

theorem test11_11 : Eventual 11 352 := by
  rw [classification 11 11 352 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test11_11

theorem test12_10 : Eventual 12 350 := by
  rw [classification 12 10 350 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test12_10

theorem test13_10 : ¬Eventual 13 380 := by
  rw [classification 13 10 380 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test13_10

theorem test193_9 : Eventual 193 5202 := by
  rw [classification 193 9 5202 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test193_9

theorem test237_9 : Eventual 237 6390 := by
  rw [classification 237 9 6390 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test237_9

theorem test238_9 : Eventual 238 6417 := by
  rw [classification 238 9 6417 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test238_9

theorem test456_9 : Eventual 456 12303 := by
  rw [classification 456 9 12303 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test456_9

theorem test2_99 : Eventual 2 495 := by
  rw [classification 2 99 495 (by decide) (by decide) rfl]
  unfold Progress.rule
  decide
#print axioms test2_99

end E612.Odd.Keel
