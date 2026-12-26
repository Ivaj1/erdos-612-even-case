import OddPort
import Odd.CrossCycle
import Odd.CrossSurface
import Odd.CrossQuery
import Odd.CrossWalk
/-! A rank-independent sufficient condition. The integer checker for
the supplied surface is external. No witness is postulated here. -/
namespace E612.Odd.Cross
variable {r d : ℕ} {P : ℚ → ℚ → ℚ}

theorem original (s : Surface P) (hr : 193 ≤ r) (hd : d=8*(3*r-1)) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C :=
  eight s hr hd

theorem original9 (s : Nine.Surface P) (hr : 3000 ≤ r) (hd : d=9*(3*r-1)) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C :=
  Nine.nine s hr hd

theorem asymptotic9 (s : Nine.Surface P) (hr : 3000 ≤ r) (hd : d=9*(3*r-1)) :
    Eventual r d := (eventual_iff (by omega : 2 ≤ r)).mpr (Nine.nine s hr hd)

theorem asymptotic (s : Surface P) (hr : 193 ≤ r) (hd : d=8*(3*r-1)) :
    Eventual r d := (eventual_iff (by omega : 2 ≤ r)).mpr (eight s hr hd)

/-- On infinitely many ranks the obstruction coexists with a proof
that the graph bound holds. -/
theorem separation {m : ℕ} (hm : 20 ≤ m) :
    Claim (Limit.rank m) (Limit.degree m) ∧
      ¬∃ F, Valid (Limit.rank m) 9 (Limit.degree m) F := by
  refine ⟨Rim.interval9 (by unfold Limit.rank;omega),?_⟩
  rintro ⟨F,v⟩
  exact Limit.no_price (by omega) v

end E612.Odd.Cross
