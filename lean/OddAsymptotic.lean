import OddClassification
namespace E612.Odd
theorem referee_asymptotic (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ (C : ℝ) (N : ℕ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d → N ≤ Fintype.card V →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    answer r (d/(3*r-1)) = true := by
  rw [← original hr hd hm]
  constructor
  · rintro ⟨C,N,h⟩
    refine ⟨max C (N : ℝ), fun V _ G _ hc hcl hm' => ?_⟩
    by_cases hn : N ≤ Fintype.card V
    · exact (h V G hc hcl hm' hn).trans (add_le_add_right (le_max_left _ _) _)
    · obtain ⟨n,s,_,hsum,hs,_,_⟩ := exists_layers_first G hc hcl (d := d)
        (fun v => hm' ▸ G.minDegree_le_degree v)
      have hdN : (G.diam : ℝ) ≤ N := by
        have hcard : G.diam + 1 ≤ Fintype.card V := by
          apply le_trans _ hsum
          calc
            _ = ∑ _i ∈ Finset.range (G.diam+1), (1 : ℕ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun i hi => by
              have := hs i (by have := Finset.mem_range.mp hi; omega)
              omega
        exact_mod_cast (show G.diam ≤ N by omega)
      have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
      have h1 : 0 < 3*(r : ℝ)-1 := by linarith
      exact (hdN.trans (le_max_right C _)).trans (le_add_of_nonneg_left (by positivity))
  · rintro ⟨C,h⟩
    exact ⟨C,0,fun V _ G _ hc hcl hmin _ => h V G hc hcl hmin⟩
#print axioms referee_asymptotic
end E612.Odd
