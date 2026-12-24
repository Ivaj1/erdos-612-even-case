import Odd.Sufficiency

/-! Quantifiers at fixed degree. The cutoff and the additive constant
may depend on r and d, but never on the graph. -/
namespace E612.Odd
open Erdos612 Finset

theorem below_order {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) : G.diam + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨x,y,w,hw,hgeo⟩ := exists_diametral_walk G hc
  have bound : (∑ _i ∈ range (G.diam+1), 1 : ℕ) ≤
      ∑ i ∈ range (G.diam+1), (bfsLayer G x i).card := by
    refine sum_le_sum ?_
    intro i hi
    exact card_pos.mpr (bfsLayer_nonempty_of_diametral w hw hgeo
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_bfsLayer_card hc x] at bound
  simpa using bound

def Eventual (r d : ℕ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
    (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C

theorem eventual_iff {r d : ℕ} (hr : 2 ≤ r) : Eventual r d ↔ Claim r d := by
  have coef : ∀ n : ℕ, (3*(r:ℝ)-1)/r * (n/d) = (3*(r:ℝ)-1)/(r*d)*n := by
    intro n; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  constructor
  · rintro ⟨C,N,h⟩
    refine ⟨max C (N:ℝ),?_⟩
    intro V _ G _ hc hcl hδ
    rw [coef]
    by_cases large : N ≤ Fintype.card V
    · exact (h V G large hc hcl hδ).trans (add_le_add le_rfl (le_max_left _ _))
    have h₁ : (G.diam:ℝ) ≤ N := by
      have := below_order G hc
      exact_mod_cast (by omega : G.diam ≤ N)
    have r₀ : (2:ℝ) ≤ r := by exact_mod_cast hr
    have h₂ : 0 ≤ 3*(r:ℝ)-1 := by linarith
    exact (h₁.trans (le_max_right C _)).trans (le_add_of_nonneg_left (by positivity))
  · rintro ⟨C,h⟩
    refine ⟨C,0,?_⟩
    intro V _ G _ _ hc hcl hδ
    rw [← coef]
    exact h V G hc hcl hδ

end E612.Odd
