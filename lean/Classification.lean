import Layer.Bound
import Layer.Tables

/-!
Erdős #612, part (i). The graph predicate EvenConjAt is unchanged.
The two classification theorems use, respectively, the multiplier and the
minimum degree as parameters. All positive cases have additive constant one.
-/
namespace E612

theorem sharp_2_8 : SharpAt 2 8 :=
  sharp_of_pot 2 1 9 6 (by decide) (by decide) phi2 (by decide) pot2

theorem sharp_3_22 : SharpAt 3 22 :=
  Table.sharp checked3_1 3 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_3_44 : SharpAt 3 44 :=
  Table.sharp checked3_2 3 2 (by decide) (by decide) rfl rfl rfl

theorem sharp_4_42 : SharpAt 4 42 :=
  Table.sharp checked4_1 4 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_4_84 : SharpAt 4 84 :=
  Table.sharp checked4_2 4 2 (by decide) (by decide) rfl rfl rfl

theorem sharp_5_68 : SharpAt 5 68 :=
  Table.sharp checked5_1 5 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_5_136 : SharpAt 5 136 :=
  Table.sharp checked5_2 5 2 (by decide) (by decide) rfl rfl rfl

theorem sharp_6_100 : SharpAt 6 100 :=
  Table.sharp checked6_1 6 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_7_138 : SharpAt 7 138 :=
  Table.sharp checked7_1 7 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_8_182 : SharpAt 8 182 :=
  Table.sharp checked8_1 8 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_9_232 : SharpAt 9 232 :=
  Table.sharp checked9_1 9 1 (by decide) (by decide) rfl rfl rfl

theorem sharp_10_288 : SharpAt 10 288 :=
  Table.sharp checked10_1 10 1 (by decide) (by decide) rfl rfl rfl

/-- All twelve exceptional parameter pairs, with C = 1. -/
theorem erdos612_even_true (r t : ℕ) (hr : 2 ≤ r)
    (h : (t = 1 ∧ r ≤ 10) ∨ (t = 2 ∧ 3 ≤ r ∧ r ≤ 5)) :
    SharpAt r (t * ((r - 1) * (3 * r + 2))) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
  · interval_cases r
    · exact sharp_2_8
    · exact sharp_3_22
    · exact sharp_4_42
    · exact sharp_5_68
    · exact sharp_6_100
    · exact sharp_7_138
    · exact sharp_8_182
    · exact sharp_9_232
    · exact sharp_10_288
  · interval_cases r
    · exact sharp_3_44
    · exact sharp_4_84
    · exact sharp_5_136

/-- Classification by multiplier, with exactly the original graph predicate. -/
theorem erdos612_even_iff (r t : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t) :
    EvenConjAt r (t * ((r - 1) * (3 * r + 2))) ↔
      (t = 1 ∧ r ≤ 10) ∨ (t = 2 ∧ 3 ≤ r ∧ r ≤ 5) := by
  constructor
  · intro h
    by_contra hn
    exact erdos612_even_false_all r t hr ht (by omega) (by omega) h
  · exact fun h => (erdos612_even_true r t hr h).conj

/-- The formulation on p. 78 of Erdős, Pach, Pollack and Tuza (1989).
Both the constant and the threshold may depend on the fixed r and d. -/
def EPPTAt (r d : ℕ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.CliqueFree (2*r) → G.minDegree = d → N ≤ Fintype.card V →
      (G.diam : ℝ) ≤ 2*(r-1)*(3*r+2) / ((2*r^2-1)*d) * Fintype.card V + C

theorem eppt_iff_even (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    EPPTAt r d ↔ EvenConjAt r d := by
  have coeff (n : ℕ) : 2*((r : ℝ)-1)*(3*r+2) / ((2*r^2-1)*d) * n =
      2*((r : ℝ)-1)*(3*r+2) / (2*r^2-1) * (n / (d : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  constructor
  · rintro ⟨C,N,h⟩
    refine ⟨max C (N : ℝ), fun V _ G _ hc hcl hm => ?_⟩
    rw [← coeff]
    by_cases hn : N ≤ Fintype.card V
    · exact (h V G hc hcl hm hn).trans (add_le_add_right (le_max_left _ _) _)
    · have hcl' : G.CliqueFree (2*r-1+1) := by rwa [show 2*r-1+1 = 2*r by omega]
      obtain ⟨n,s,_,hsum,hs,_,_⟩ := exists_layers_first G hc hcl' (d := d)
        (fun v => hm ▸ G.minDegree_le_degree v)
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
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have h1 : 0 < (r : ℝ)-1 := by linarith
      have h2 : 0 < 2*(r : ℝ)^2-1 := by nlinarith
      exact (hdN.trans (le_max_right C _)).trans (le_add_of_nonneg_left (by positivity))
  · rintro ⟨C,h⟩
    refine ⟨C,0,fun V _ G _ hc hcl hm _ => ?_⟩
    rw [coeff]
    exact h V G hc hcl hm

/-- Erdős #612(i) in the original degree and divisibility notation. -/
theorem erdos612_even_classification (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hdiv : (r - 1) * (3 * r + 2) ∣ d) :
    EvenConjAt r d ↔ (r,d) ∈ ([(2,8), (3,22), (3,44), (4,42), (4,84),
      (5,68), (5,136), (6,100), (7,138), (8,182), (9,232), (10,288)] : List (ℕ × ℕ)) := by
  obtain ⟨t, h⟩ := hdiv
  rw [Nat.mul_comm] at h
  have ht : 1 ≤ t := Nat.pos_of_ne_zero (by intro ht; rw [ht, zero_mul] at h; omega)
  rw [h, erdos612_even_iff r t hr ht]
  constructor
  · rintro (⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩) <;> interval_cases r <;> decide
  · intro hx
    rw [← h] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;>
      obtain ⟨rfl,rfl⟩ := h0 <;> norm_num at h ⊢ <;> omega

/-- Classification including the asymptotic threshold in the paper. -/
theorem erdos612_eppt_classification (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hdiv : (r - 1) * (3 * r + 2) ∣ d) :
    EPPTAt r d ↔ (r,d) ∈ ([(2,8), (3,22), (3,44), (4,42), (4,84),
      (5,68), (5,136), (6,100), (7,138), (8,182), (9,232), (10,288)] : List (ℕ × ℕ)) :=
  (eppt_iff_even r d hr hd).trans (erdos612_even_classification r d hr hd hdiv)

end E612

#print axioms E612.sharp_2_8
#print axioms E612.sharp_3_22
#print axioms E612.sharp_3_44
#print axioms E612.sharp_4_42
#print axioms E612.sharp_4_84
#print axioms E612.sharp_5_68
#print axioms E612.sharp_5_136
#print axioms E612.sharp_6_100
#print axioms E612.sharp_7_138
#print axioms E612.sharp_8_182
#print axioms E612.sharp_9_232
#print axioms E612.sharp_10_288
#print axioms E612.erdos612_even_true
#print axioms E612.erdos612_even_iff
#print axioms E612.erdos612_even_classification
#print axioms E612.erdos612_eppt_classification
