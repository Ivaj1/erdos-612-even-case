import Odd.KeelRanks42
import Odd.KeelRanks117
import Odd.KeelRanks238

/-! The three graph assertions on the right of Fan.exact_reduction.
No previous catalog computation is needed to check this module. -/
namespace E612.Odd.Keel
set_option maxHeartbeats 5000000

theorem completed :
    (∀ r : ℕ, 42≤r → r≤80 → Eventual r (9*(3*r-1))) ∧
    (∀ r : ℕ, 117≤r → r≤192 → Eventual r (9*(3*r-1))) ∧
    (∀ r : ℕ, 238≤r → r≤455 → Eventual r (9*(3*r-1))) :=
  ⟨ranks42_eventual, ranks117_eventual, ranks238_eventual⟩

theorem remaining_graphs {r d : ℕ}
    (h : (42≤r ∧ r≤80) ∨ (117≤r ∧ r≤192) ∨ (238≤r ∧ r≤455)) (hd : d=9*(3*r-1)) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C := by
  subst d
  rcases h with ⟨l,u⟩|⟨l,u⟩|⟨l,u⟩
  · exact completed.1 r l u
  · exact completed.2.1 r l u
  exact completed.2.2 r l u

theorem rank_count :
    ((List.range 456).filter fun r => decide
      ((42≤r ∧ r≤80) ∨ (117≤r ∧ r≤192) ∨ (238≤r ∧ r≤455))).length = 333 ∧
    6906542+333=6906875 := by decide +kernel

end E612.Odd.Keel
