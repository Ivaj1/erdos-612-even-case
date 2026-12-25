import OddHex
import Odd.LoopFilter
import Odd.LoopBarrier
import Odd.LoopSmooth
import Odd.ShearFloor
import Odd.ShearInventory

/-! Graph-level statements for the boundary and affine correction proofs. -/
namespace E612.Odd.Shear
open Progress (rule)
variable {r t d : ℕ}

theorem original (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d = t*(3*r-1))
    (done : ¬waiting r t) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔ rule r t := by
  subst d
  exact explicit_iff hr ht done

theorem sharp (hr : 2 ≤ r) (ht : 0 < t) (done : ¬waiting r t) :
    rule r t ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [← Progress.resolve_sharp hr ht,← Progress.resolve_iff hr ht,explicit_iff hr ht done]

/-- The exact word and discharging machinery continues to apply in
the smaller inventory. -/
theorem residual (h : waiting r t) :
    Claim r (t*(3*r-1)) ↔
      ¬∃ n a, Discharge.Residual r t (t*(3*r-1)) n a := by
  have b := waiting_bounds h
  exact Discharge.original ⟨by omega,by omega,by omega,rfl⟩

end E612.Odd.Shear
