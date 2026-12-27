import Odd.FrostSound
import Odd.FrostData0
import Odd.FrostData1
import Odd.FrostData2
import Odd.FrostData3
import Odd.ChamberFinish

/-! Complete the multiplier eight for every admissible rank. -/
namespace E612.Odd.Fan
open Cross.Strip.Slab.Gully.Tile.Wide.Frost
set_option maxHeartbeats 3500000
variable {r d : ℕ}

theorem frost (lo : 46≤r) (hi : r≤85) (hd : d=8*(3*r-1)) : Claim r d := by
  by_cases k46 : r ≤ 47
  · exact claim8 good46 full46 (by omega) k46 hd
  by_cases k48 : r ≤ 49
  · exact claim8 good48 full48 (by omega) k48 hd
  by_cases k50 : r ≤ 51
  · exact claim8 good50 full50 (by omega) k50 hd
  by_cases k52 : r ≤ 53
  · exact claim8 good52 full52 (by omega) k52 hd
  by_cases k54 : r ≤ 55
  · exact claim8 good54 full54 (by omega) k54 hd
  by_cases k56 : r ≤ 57
  · exact claim8 good56 full56 (by omega) k56 hd
  by_cases k58 : r ≤ 59
  · exact claim8 good58 full58 (by omega) k58 hd
  by_cases k60 : r ≤ 62
  · exact claim8 good60 full60 (by omega) k60 hd
  by_cases k63 : r ≤ 65
  · exact claim8 good63 full63 (by omega) k63 hd
  by_cases k66 : r ≤ 67
  · exact claim8 good66 full66 (by omega) k66 hd
  by_cases k68 : r ≤ 70
  · exact claim8 good68 full68 (by omega) k68 hd
  by_cases k71 : r ≤ 73
  · exact claim8 good71 full71 (by omega) k71 hd
  by_cases k74 : r ≤ 76
  · exact claim8 good74 full74 (by omega) k74 hd
  by_cases k77 : r ≤ 79
  · exact claim8 good77 full77 (by omega) k77 hd
  by_cases k80 : r ≤ 82
  · exact claim8 good80 full80 (by omega) k80 hd
  exact claim8 good83 full83 (by omega) hi hd

theorem eight (hr : 2≤r) (hd : d=8*(3*r-1)) : Claim r d := by
  by_cases e : Wide.remaining r 8
  · unfold Wide.remaining at e
    exact frost (by omega) (by omega) hd
  exact (Wide.explicit_iff hr (by decide) hd e).mpr (by unfold Progress.rule;omega)

/-- The original asymptotic assertion for the whole t=8 family. -/
theorem original_eight (hr : 2≤r) (hd : d=8*(3*r-1)) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C :=
  (eventual_iff hr).mpr (eight hr hd)
end E612.Odd.Fan
