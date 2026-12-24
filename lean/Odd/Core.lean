import Odd.Sufficiency
import Odd.Necessity

namespace E612.Odd

/-- An exact decidable classification, with no cutoff on either parameter. -/
theorem classification {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ classify r t = true := by
  rw [classify,decide_eq_true_eq]
  exact ⟨necessary hr ht,sufficient hr ht⟩

theorem negative_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    ¬Claim r (t*(3*r-1)) ↔ classify r t = false := by
  rw [classification hr ht]
  simp

/-- With the original degree as input. -/
theorem classification_degree {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Claim r d ↔ classify r (d / (3*r-1)) = true := by
  have he := Nat.div_mul_cancel hm
  have ht : 0 < d / (3*r-1) := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_mul] at he
    omega
  have H := classification hr ht
  rwa [he] at H

/-- Absence of a potential is equivalent to a strictly profitable closed walk.
Each of its repetitions gives an actual graph via capped_path. -/
theorem cycle_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    let d := t*(3*r-1)
    let p := r*t
    ¬Claim r d ↔ ∃ (s : Finset (Fin (width d p))) (l n : ℕ),
      s.card = d ∧ Path (2*r) (hub s d) (hub s d) l n ∧ n < p*l := by
  intro d p
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply sufficient hr ht
    have hd : 0 < d := Nat.mul_pos ht (by omega)
    have hw : d ≤ width d p := by unfold width budget; omega
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (width d p)))) (n := d) (by simpa using hw)
    apply potential
    intro a b l n u
    exact path_bound s hs hd (by omega) (by unfold width budget; omega)
      (fun l n q => h s l n hs q) u
  · rintro ⟨s,l,n,hs,u,hlt⟩ hc
    exact hlt.not_ge (hub_bound hr ht hc s hs u)
end E612.Odd
