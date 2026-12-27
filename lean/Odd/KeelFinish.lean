import Odd.FanFinish
import Odd.KeelProof

/-! The complete rule for part (ii), including the nonmonotone cases. -/
namespace E612.Odd.Keel
open Progress (rule)

theorem classification :
    ∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t) :=
  Fan.exact_reduction.mpr completed

variable {r t d : ℕ}

theorem explicit_iff (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) :
    Claim r d ↔ rule r t :=
  (eventual_iff hr).symm.trans (classification r t d hr ht hd)

theorem original (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
     (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)) :=
  classification r t d hr ht hd

end E612.Odd.Keel
