import OddClassification
import Odd.Replace
import Odd.Eventual
import Odd.Multiples
import Odd.FiveBound
import Odd.FiveTable
import Odd.FourBound
import Odd.FourTable
import Odd.Atlas
import Odd.GridData
import Odd.GridBound
import Odd.GridSmall
import Odd.Middle

/-! EPPT (ii), exact minimum degree. All t ≥ 10 are false once r ≥ 1024.
The finite band below this rank has additional covered intervals. -/
namespace E612.Odd
namespace Stroke

set_option maxRecDepth 65536 in
theorem count : book.length = 409 := by decide +kernel

theorem entry {i t : ℕ} {bs : List Batch} (h : verified i bs)
    (lo : i ≤ t) (hi : t < i+bs.length) :
    (bs.getD (t-i) ⟨0,0,[]⟩).ok t = true := by
  induction bs generalizing i with
  | nil => simp at hi; omega
  | cons b bs ih =>
    rw [verified] at h
    by_cases he : i = t
    · subst i; simpa [List.getD] using h.1
    rw [show t-i = (t-(i+1))+1 by omega]
    have e := ih h.2 (by omega) (by simp at hi; omega)
    simpa only [List.getD,List.getElem?_cons_succ] using e

def batch (t : ℕ) := book.getD (t-10) ⟨0,0,[]⟩

theorem batch_ok {t : ℕ} (lo : 10 ≤ t) (hi : t < 419) :
    (batch t).ok t = true :=
  entry verified_book lo (by rw [count]; omega)

theorem cutoff {t : ℕ} (lo : 10 ≤ t) (hi : t < 419) : (batch t).first ≤ 1024 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (batch_ok lo hi)).1).2

theorem tail {r t : ℕ} (hr : 2 ≤ r) (lo : 10 ≤ t) (hi : t < 419)
    (hb : (batch t).first ≤ r) : ¬Claim r (t*(3*r-1)) :=
  Batch.sound hr (by omega) hb (batch_ok lo hi)

/-- Smaller factors can have a better bound on the rank. -/
def fromFactor (t m : ℕ) :=
  if 10 ≤ t/m ∧ m ∣ t then (batch (t/m)).first else (batch t).first

def frontier (t : ℕ) :=
  min (batch t).first (min (fromFactor t 2) (min (fromFactor t 3) (fromFactor t 4)))

/-- Combine the stage cutoffs with the two-slope estimate. -/
def threshold (t : ℕ) := if 214 ≤ t then min 384 (frontier t) else frontier t

theorem threshold_le (t : ℕ) : threshold t ≤ frontier t := by
  unfold threshold; split <;> omega

theorem frontier_le {t : ℕ} (lo : 10 ≤ t) (hi : t < 419) : frontier t ≤ 1024 :=
  (min_le_left _ _).trans (cutoff lo hi)

theorem fromFactor_false {r t m : ℕ} (hr : 2 ≤ r) (lo : 10 ≤ t) (hi : t < 419)
    (hm : 0 < m) (h : fromFactor t m ≤ r) : ¬Claim r (t*(3*r-1)) := by
  unfold fromFactor at h
  split at h
  next g =>
    have h' := tail hr g.1 (lt_of_le_of_lt (Nat.div_le_self _ _) hi) h
    have hm' := multiple hr (by omega : 0 < t/m) hm h'
    rwa [Nat.div_mul_cancel g.2] at hm'
  exact tail hr lo hi h

theorem frontier_false {r t : ℕ} (hr : 2 ≤ r) (lo : 10 ≤ t) (hi : t < 419)
    (h : frontier t ≤ r) : ¬Claim r (t*(3*r-1)) := by
  unfold frontier at h
  rcases min_le_iff.mp h with h|h
  · exact tail hr lo hi h
  rcases min_le_iff.mp h with h|h
  · exact fromFactor_false hr lo hi (by decide) h
  rcases min_le_iff.mp h with h|h
  · exact fromFactor_false hr lo hi (by decide) h
  · exact fromFactor_false hr lo hi (by decide) h

theorem threshold_false {r t : ℕ} (hr : 2 ≤ r) (lo : 10 ≤ t) (hi : t < 419)
    (h : threshold t ≤ r) : ¬Claim r (t*(3*r-1)) := by
  by_cases lt : frontier t ≤ r
  · exact frontier_false hr lo hi lt
  unfold threshold at h
  split at h
  · exact long_negative (by omega) (by omega)
  · contradiction

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem medium_table : ∀ i : Fin 202, i.val+12 ≠ 13 → frontier (i.val+12) ≤ 384 := by
  decide +kernel

theorem medium_le {t : ℕ} (lo : 12 ≤ t) (hne : t ≠ 13) : threshold t ≤ 384 := by
  by_cases hi : 214 ≤ t
  · simp only [threshold,ite_eq_left hi]; exact min_le_left _ _
  apply le_trans (threshold_le t)
  have h := medium_table ⟨t-12,by omega⟩ (by dsimp; omega)
  simpa only [Nat.sub_add_cancel lo] using h

theorem three_thresholds {t : ℕ} (ht : t = 10 ∨ t = 11 ∨ t = 13) :
    threshold t = 1024 := by
  rcases ht with rfl|rfl|rfl <;> decide +kernel

end Stroke

theorem large_false {r t : ℕ} (hr : 1024 ≤ r) (ht : 10 ≤ t) :
    ¬Claim r (t*(3*r-1)) := by
  by_cases hi : 419 ≤ t
  · exact uniform_false (by omega) hi
  exact Stroke.tail (by omega) ht (by omega) ((Stroke.cutoff ht (by omega)).trans hr)

theorem medium_false {r t : ℕ} (hr : 384 ≤ r) (lo : 12 ≤ t) (hne : t ≠ 13) :
    ¬Claim r (t*(3*r-1)) := by
  by_cases hi : 419 ≤ t
  · exact uniform_false (by omega) hi
  exact Stroke.threshold_false (by omega) (by omega) (by omega)
    ((Stroke.medium_le lo hne).trans hr)

theorem third {r : ℕ} (hr : 2 ≤ r) : Claim r (3*(3*r-1)) := by
  by_cases hi : 16 ≤ r
  · exact Grid.claim Grid.verified hi
  by_cases lo : r ≤ 12
  · rw [odd_iff hr (by decide : 0 < 3)]
    interval_cases r <;> decide +kernel
  interval_cases r
  · exact Table.Thirty.via_table hr (by decide) checked13_3 rfl rfl rfl
  · exact Table.Thirty.via_table hr (by decide) checked14_3 rfl rfl rfl
  · exact Table.Thirty.via_table hr (by decide) checked15_3 rfl rfl rfl

theorem first_three {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (top : t ≤ 3) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 3
  · subst t; exact third hr
  exact small hr ht (by omega)

theorem fourth {r : ℕ} (hr : 64 ≤ r) : Claim r (4*(3*r-1)) :=
  Four.claim Four.verified hr

theorem first_four {r t : ℕ} (hr : 64 ≤ r) (ht : 0 < t) (top : t ≤ 4) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 4
  · subst t; exact fourth hr
  exact first_three (by omega) ht (by omega)

theorem fifth {r : ℕ} (hr : 507 ≤ r) : Claim r (5*(3*r-1)) :=
  Five.claim Five.verified hr

theorem first_five {r t : ℕ} (hr : 507 ≤ r) (ht : 0 < t) (top : t ≤ 5) :
    Claim r (t*(3*r-1)) := by
  by_cases he : t = 5
  · subst t; exact fifth hr
  exact first_four (by omega) ht (by omega)

theorem large_true_range {r t : ℕ} (hr : 1024 ≤ r) (ht : 0 < t) :
    (t ≤ 5 → Claim r (t*(3*r-1))) ∧ (Claim r (t*(3*r-1)) → t ≤ 9) :=
  ⟨first_five (by omega) ht,fun h => by by_contra! hh; exact large_false hr hh h⟩

def covered (r t : ℕ) : Prop := 10 ≤ t ∧ t < 419 ∧ Stroke.threshold t ≤ r
instance (r t : ℕ) : Decidable (covered r t) := by unfold covered; infer_instance

def residual (r : ℕ) := (inventory r).filter fun t =>
  decide (4 ≤ t ∧ ((r < 64 ∨ 5 ≤ t) ∧ (r < 507 ∨ 6 ≤ t)) ∧ ¬covered r t)

theorem mem_residual {r t : ℕ} : t ∈ residual r ↔
    13 ≤ r ∧ 4 ≤ t ∧ ((r < 64 ∨ 5 ≤ t) ∧ (r < 507 ∨ 6 ≤ t)) ∧ ¬high r t ∧ test r t = false ∧
      (t < 10 ∨ r < Stroke.threshold t) := by
  rw [residual,List.mem_filter,mem_inventory,decide_eq_true_eq]
  unfold covered
  constructor
  · rintro ⟨⟨hr,_,h,e⟩,ht,hs,hc⟩
    have hh : t < 419 := by by_contra! h'; exact h (.inl h')
    exact ⟨hr,ht,hs,h,e,by omega⟩
  · rintro ⟨hr,ht,hs,h,e,b⟩
    exact ⟨⟨hr,by omega,h,e⟩,by omega⟩

theorem residual_bounds {r t : ℕ} (h : t ∈ residual r) :
    13 ≤ r ∧ 4 ≤ t ∧ ((r < 64 ∨ 5 ≤ t) ∧ (r < 507 ∨ 6 ≤ t)) ∧ (t ≤ 9 ∨ (r < 1024 ∧ t < 419)) := by
  obtain ⟨hr,ht,hs,hg,_,hb⟩ := mem_residual.mp h
  have hi : t < 419 := by by_contra! hh; exact hg (.inl hh)
  by_cases he : 10 ≤ t
  · have := (Stroke.threshold_le t).trans (Stroke.frontier_le he hi); omega
  · omega

theorem small_residual {r t : ℕ} (hr : 13 ≤ r) (ht : 4 ≤ t) (hu : t ≤ 9)
    (hs : (r < 64 ∨ 5 ≤ t) ∧ (r < 507 ∨ 6 ≤ t)) :
    t ∈ residual r := by
  rw [mem_residual]
  exact ⟨hr,ht,hs,by unfold high; omega,no_test hr ht hu,Or.inl (by omega)⟩

theorem large_residual {r t : ℕ} (hr : 1024 ≤ r) :
    t ∈ residual r ↔ 6 ≤ t ∧ t ≤ 9 := by
  constructor
  · intro h
    obtain ⟨_,ht,hs,hb⟩ := residual_bounds h
    omega
  · rintro ⟨ht,hu⟩; exact small_residual (by omega) (by omega) hu (by omega)

theorem extra_residual {r t : ℕ} (hr : 13 ≤ r) (ht : t = 10 ∨ t = 11 ∨ t = 13) :
    t ∈ residual r ↔ r < 1024 := by
  rw [mem_residual,Stroke.three_thresholds ht]
  constructor
  · rintro ⟨_,_,_,_,_,h⟩; omega
  · intro lo
    exact ⟨hr,by omega,by omega,by unfold high; omega,no_extra_test hr ht,.inr lo⟩

theorem medium_residual {r t : ℕ} (hr : 384 ≤ r) :
    t ∈ residual r ↔ (t = 5 ∧ r < 507) ∨ (6 ≤ t ∧ t ≤ 9) ∨
      ((t = 10 ∨ t = 11 ∨ t = 13) ∧ r < 1024) := by
  by_cases ht : t = 10 ∨ t = 11 ∨ t = 13
  · rw [extra_residual (by omega) ht]; omega
  constructor
  · intro h
    obtain ⟨_,h₁,h₂,_,_,h₃⟩ := mem_residual.mp h
    by_cases hi : 12 ≤ t
    · have := Stroke.medium_le hi (by omega); omega
    omega
  · intro h
    exact small_residual (by omega) (by omega) (by omega) (by omega)

/-- The reduced search is used precisely on residual inputs. -/
def improved (r t : ℕ) : Bool :=
  if r < 13 then answer r t
  else if t ≤ 3 then true
  else if 64 ≤ r ∧ t = 4 then true
  else if 507 ≤ r ∧ t = 5 then true
  else if high r t then false
  else if covered r t then false
  else if test r t then false
  else Replace.evaluate r t

theorem reaches {r t : ℕ} (h : t ∈ residual r) :
    improved r t = Replace.evaluate r t := by
  rw [residual,List.mem_filter,decide_eq_true_eq] at h
  obtain ⟨hr,ht,hh,he⟩ := mem_inventory.mp h.1
  have ht4 := h.2.1
  have hs := h.2.2.1
  simp only [improved,ite_eq_right (by omega : ¬r < 13),ite_eq_right (by omega : ¬t ≤ 3),
    ite_eq_right (by omega : ¬(64 ≤ r ∧ t = 4)),ite_eq_right (by omega : ¬(507 ≤ r ∧ t = 5)),
    ite_eq_right hh,ite_eq_right h.2.2.2,he,ite_eq_right (by decide : ¬false = true)]

theorem improved_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ improved r t = true := by
  unfold improved
  split
  · exact odd_iff hr ht
  next h =>
    split
    next g => exact iff_of_true (first_three hr ht g) rfl
    split
    next g =>
      obtain ⟨hg,rfl⟩ := g
      exact iff_of_true (fourth hg) rfl
    split
    next g =>
      obtain ⟨hg,rfl⟩ := g
      exact iff_of_true (fifth hg) rfl
    split
    next g => exact iff_of_false (high_false (by omega) g) (by decide)
    split
    next g => exact iff_of_false (Stroke.threshold_false hr g.1 g.2.1 g.2.2) (by decide)
    split
    next g => exact iff_of_false (test_false (by omega) ht g) (by decide)
    exact Replace.exact_iff hr ht

theorem agrees {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) : improved r t = answer r t := by
  apply Bool.eq_iff_iff.mpr
  rw [← improved_iff hr ht,← odd_iff hr ht]

theorem improved_original {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    improved r (d/(3*r-1)) = true := by
  have ht : 0 < d/(3*r-1) := by
    have e := Nat.div_mul_cancel hm
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at e
    omega
  rw [agrees hr ht,original hr hd hm]

theorem improved_eventual {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Eventual r d ↔ improved r (d/(3*r-1)) = true := by
  have ht : 0 < d/(3*r-1) := by
    have e := Nat.div_mul_cancel hm
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at e
    omega
  rw [eventual_iff hr,eppt_ii hr hd hm,agrees hr ht]

theorem improved_sharp {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    improved r t = true ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [agrees hr ht,sharp_iff hr ht]

/-- Return only explicit results. A caller can always inspect an input
without accidentally evaluating the general state space. -/
def report (r t : ℕ) : Option Bool :=
  if r < 13 then some (answer r t)
  else if t ≤ 3 then some true
  else if 64 ≤ r ∧ t = 4 then some true
  else if 507 ≤ r ∧ t = 5 then some true
  else if high r t then some false
  else if covered r t then some false
  else if test r t then some false
  else none

theorem report_none {r t : ℕ} : report r t = none ↔ t ∈ residual r := by
  rw [residual,List.mem_filter,decide_eq_true_eq,mem_inventory]
  constructor
  · intro h
    unfold report at h
    split_ifs at h
    exact ⟨⟨by omega,by omega,by assumption,by simp_all⟩,by omega,by omega,by assumption⟩
  · rintro ⟨⟨hr,_,hh,he⟩,ht,hs,hc⟩
    simp only [report,ite_eq_right (by omega : ¬r < 13),ite_eq_right (by omega : ¬t ≤ 3),
      ite_eq_right (by omega : ¬(64 ≤ r ∧ t = 4)),ite_eq_right (by omega : ¬(507 ≤ r ∧ t = 5)),
      ite_eq_right hh,ite_eq_right hc,he,ite_eq_right (by decide : ¬false = true)]

theorem report_some {r t : ℕ} {b : Bool} (hr : 2 ≤ r) (ht : 0 < t)
    (hb : report r t = some b) : Claim r (t*(3*r-1)) ↔ b = true := by
  have eq : improved r t = (report r t).getD (Replace.evaluate r t) := by
    unfold improved report
    split_ifs <;> rfl
  rw [improved_iff hr ht,eq,hb]
  rfl

end E612.Odd
