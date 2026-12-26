import Odd.StripDataEight
import Odd.StripDataNine
import Odd.StripDataMiddle
import Odd.StripQuery

/-! Explicit statement of the graph bound, conditional on the supplied
finite certificates. See PART-II-V18.md for the precise evidence levels. -/
namespace E612.Odd.Cross.Strip
open Progress (rule)
variable {r t d : ℕ}

theorem original (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (c : Certificates) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔
    (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
     (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)) := by
  subst d
  exact explicit_iff hr ht c

theorem asymptotic (hr : 2 ≤ r) (ht : 0<t) (c : Certificates) :
    Eventual r (t*(3*r-1)) ↔ rule r t := by
  rw [eventual_iff hr,explicit_iff hr ht c]

end E612.Odd.Cross.Strip
