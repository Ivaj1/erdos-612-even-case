import OddGully
import Odd.JumpHull
import Odd.JumpRanks
import Odd.JumpWitness
import Odd.JumpSlope

/-! Two ways to finish the remaining positive cases. The first reduction
is exact in both directions. The second is a sufficient block test. -/
namespace E612.Odd.Jump
open Cross.Strip.Slab.Gully
set_option maxHeartbeats 3000000

def Regions (L H t : ℕ) := ∃ M, Vertices M L H t
def Classified :=
  ∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ Progress.rule r t)

theorem reduction :
    Classified ↔ Regions 46 85 8 ∧ Regions 42 192 9 ∧ Regions 199 455 9 := by
  unfold Classified Regions
  rw [Gully.finite_reduction,vertices_all (L:=46) (t:=8) (by decide) (by decide),
    vertices_all (L:=42) (t:=9) (by decide) (by decide),
    vertices_all (L:=199) (t:=9) (by decide) (by decide)]

def Halves :=
  ∀ v ∈ Cross.Strip.intervals, 199 ≤ v.1 → v.1 ≤ 455 → ∃ u G, HalfPlan v.1 v.2 u G

theorem halves_iff :
    Halves ↔ ∀ v ∈ Cross.Strip.intervals, 199 ≤ v.1 → v.1 ≤ 455 → ∃ G, Cross.Strip.Block v.1 v.2 G := by
  unfold Halves
  have e : Cross.Strip.intervals.all (fun v => decide (v.1≤v.2)) = true := by decide +kernel
  constructor
  · intro h v hv lo hi
    exact (some_half_iff (by omega : 193 ≤ v.1) (of_decide_eq_true
      (List.all_eq_true.mp e v hv))).mpr (h v hv lo hi)
  intro h v hv lo hi
  exact (some_half_iff (by omega : 193 ≤ v.1) (of_decide_eq_true
    (List.all_eq_true.mp e v hv))).mp (h v hv lo hi)

theorem of_halves (h : Halves) : Regions 199 455 9 := by
  apply (vertices_all (by decide) (by decide)).mpr
  intro r lo hi
  obtain ⟨v,hv,a,b,d⟩ := Cross.Strip.covered (by omega : 193≤r) (by omega : r<1600)
  have split : Cross.Strip.intervals.all
      (fun pair => decide (pair.2 < 199 ∨ 199 ≤ pair.1)) = true := by decide +kernel
  have cut := of_decide_eq_true (List.all_eq_true.mp split v hv)
  obtain ⟨_,_,j⟩ := h v hv (by omega) (by omega)
  exact (eventual_iff (by omega)).mpr (j.claim a b d rfl)

theorem of_mixed (small8 : Regions 46 85 8) (small9 : Regions 42 192 9) (h : Halves) :
    Classified := reduction.mpr ⟨small8,small9,of_halves h⟩

theorem original_reduction :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) →
      ((∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
        (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔
        (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
         (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)))) ↔
      Regions 46 85 8 ∧ Regions 42 192 9 ∧ Regions 199 455 9 := by
  have eq (r d n : ℕ) : (3*(r:ℝ)-1)/r * (n/d) = (3*(r:ℝ)-1)/(r*d)*n := by
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  simp only [eq]
  exact reduction

theorem no_common :
    ¬Port.Common 46 85 8 ∧ ¬Port.Common 42 192 9 ∧ ¬Port.Common 199 455 9 :=
  ⟨full_mixed8_46,full_mixed9_42,full_mixed9_199⟩

theorem no_mesh (k : ℕ) (l : 1≤k) (h : k≤4) :
    (¬∃ H, Fits ⟨8,k,46,85,3,5⟩ H) ∧
    (¬∃ H, Fits ⟨9,k,42,192,7,13⟩ H) ∧
    (¬∃ H, Fits ⟨9,k,199,455,7,13⟩ H) := by
  interval_cases k
  · exact ⟨no_t8k1r46,no_t9k1r42,no_t9k1r199⟩
  · exact ⟨no_t8k2r46,no_t9k2r42,no_t9k2r199⟩
  · exact ⟨no_t8k3r46,no_t9k3r42,no_t9k3r199⟩
  · exact ⟨no_t8k4r46,no_t9k4r42,no_t9k4r199⟩

theorem no_excess_slope : ¬Balance.Family 42 192 9 ∧ ¬Balance.Family 199 455 9 :=
  ⟨Balance.full42,Balance.full199⟩

end E612.Odd.Jump
