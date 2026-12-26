import Odd.WeaveEight
import Odd.WeaveHeights
import Odd.VaryFloor
import OddPrism
import Odd.WeaveQuery

/-! Unconditional kernel frontier and pointwise certificate interface.
The two frontiers have separate predicates and separate counts. -/
namespace E612.Odd.Weave
open Progress (rule)
variable {r t d : ℕ}

theorem original (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d = t*(3*r-1))
    (done : ¬waiting r t) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔ rule r t := by
  subst d
  exact explicit_iff hr ht done

theorem with_certificate (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d = t*(3*r-1))
    (done : ¬unknown r t) (cert : waiting r t → Evidence r t) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔ rule r t := by
  subst d
  exact conditional_iff hr ht done cert

theorem asymptotic (hr : 2 ≤ r) (ht : 0 < t) (done : ¬waiting r t) :
    Eventual r (t*(3*r-1)) ↔ rule r t := by
  rw [eventual_iff hr,explicit_iff hr ht done]
end E612.Odd.Weave
