import OddClassification

/-! The simple necessary condition. Its sufficiency will be proved only
outside a specified finite set of inputs in OddProgress. -/
namespace E612.Odd.Progress

def rule (r t : ℕ) : Prop :=
  r=2 ∨ t ≤ 9 ∨ (t=10 ∧ (r ≤ 9 ∨ r=12)) ∨ (t=11 ∧ r ≤ 15) ∨
  (r ≤ 7 ∧ t ≤ 13) ∨ (r ≤ 6 ∧ t ≤ 14) ∨ (r ≤ 4 ∧ t ≤ 16) ∨ (r ≤ 3 ∧ t ≤ 21)

theorem initial {r t : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 12) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  rw [odd_iff hr ht]
  interval_cases r <;> norm_num [rule,answer] <;> omega

end E612.Odd.Progress
