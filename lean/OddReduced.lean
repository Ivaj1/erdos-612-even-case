import Odd.Bottleneck
import OddInfinite
import Odd.PulseEight
import Odd.PulseNine
import Odd.Bands

/-! An explicit partial classification of Erdős #612(ii). The small
unevaluated columns are stated as intervals, including isolated gaps.
The exact finite algorithm is kept separate from the explicit result. -/
namespace E612.Odd.Reduced

theorem first_eight {r t : ℕ} (hr : 1799402 ≤ r) (ht : 0 < t) (top : t ≤ 8) :
    Claim r (t*(3*r-1)) := by
  by_cases e : t=8
  · subst t
    exact Pulse.eight hr
  exact first_seven (by omega) ht (by omega)

theorem first_nine {r t : ℕ} (hr : 37475205 ≤ r) (ht : 0 < t) (top : t ≤ 9) :
    Claim r (t*(3*r-1)) := by
  by_cases e : t=9
  · subst t
    exact Pulse.nine hr
  exact first_eight (by omega) ht (by omega)

theorem large_iff {r t : ℕ} (hr : 37475205 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ t ≤ 9 := by
  refine ⟨fun h => ?_,first_nine hr ht⟩
  by_contra! e
  exact Strip.rank_false_from_53 (by omega) e h

theorem large_except_nine {r t : ℕ} (hr : 1799402 ≤ r) (ht : 0 < t) (hne : t ≠ 9) :
    Claim r (t*(3*r-1)) ↔ t ≤ 8 := by
  refine ⟨fun h => ?_,first_eight hr ht⟩
  by_contra! e
  exact Strip.rank_false_from_53 (by omega) (by omega) h

theorem large_degree {r d : ℕ} (hr : 37475205 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Claim r d ↔ d ≤ 9*(3*r-1) := by
  obtain ⟨t,rfl⟩ := hm
  have ht : 0 < t := by by_contra! h; rw [show t=0 by omega,mul_zero] at hd; omega
  rw [mul_comm (3*r-1) t,large_iff hr ht,mul_le_mul_iff_left₀ (show 0 < 3*r-1 by omega)]

/-- Classification for all sufficiently large ranks, stated for graphs. -/
theorem large_asymptotic {r d : ℕ} (hr : 37475205 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔ d ≤ 9*(3*r-1) :=
  (eventual_iff (r:=r) (d:=d) (by omega)).trans (large_degree hr hd hm)

def low (r t : ℕ) : Prop :=
  16 ≤ r ∧ ((t = 4 ∧ r < 64) ∨ (t = 5 ∧ r < 507) ∨ (t = 6 ∧ r < 380) ∨
    (t = 7 ∧ r < 3262) ∨ (t = 8 ∧ r < 1799402) ∨ (t = 9 ∧ r < 37475205))

def waiting (r t : ℕ) : Prop := low r t ∨ (13 ≤ r ∧ Strip.hole r t)

instance (r t : ℕ) : Decidable (low r t) := by unfold low; infer_instance
instance (r t : ℕ) : Decidable (waiting r t) := by unfold waiting; infer_instance

set_option maxHeartbeats 1600000 in
theorem classified {r t : ℕ} (hr : 13 ≤ r) (ht : 0 < t) (e : ¬waiting r t) :
    Claim r (t*(3*r-1)) ↔ t ≤ 9 := by
  constructor
  · intro h
    by_contra! hi
    exact Strip.outside hr hi (fun hh => e (.inr ⟨hr,hh⟩)) h
  intro hi
  by_cases ha : r ≤ 15
  · exact through_fifteen hr ha ht hi
  have z : ¬low r t := fun h => e (.inl h)
  unfold low at z
  by_cases small : t ≤ 3
  · exact first_three (by omega) ht small
  interval_cases t
  · exact fourth (by omega)
  · exact fifth (by omega)
  · exact sixth (by omega)
  · exact seventh (by omega)
  · exact Pulse.eight (by omega)
  · exact Pulse.nine (by omega)

theorem waiting_bounds {r t : ℕ} (h : waiting r t) :
    13 ≤ r ∧ r < 37475205 ∧ 4 ≤ t ∧ t ≤ 13 := by
  unfold waiting low Strip.hole at h
  omega

def pending (r : ℕ) := (List.range 14).filter fun t => decide (waiting r t)

theorem mem_pending {r t : ℕ} : t ∈ pending r ↔ waiting r t := by
  rw [pending,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (waiting_bounds h).2.2.2,h⟩⟩

theorem finite_pending : {p : ℕ × ℕ | p.2 ∈ pending p.1}.Finite := by
  apply ((Set.finite_Icc (13:ℕ) 37475204).prod (Set.finite_Icc (4:ℕ) 13)).subset
  intro p h
  have := waiting_bounds (mem_pending.mp (show p.2 ∈ pending p.1 from h))
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- No finite state search is entered by this function. -/
def verdict (r t : ℕ) : Option Bool :=
  if waiting r t then none else some (if r ≤ 12 then answer r t else decide (t ≤ 9))

theorem verdict_none {r t : ℕ} : verdict r t = none ↔ t ∈ pending r := by
  rw [mem_pending]
  by_cases h : waiting r t <;> simp [verdict,h]

theorem verdict_some {r t : ℕ} {b : Bool} (hr : 2 ≤ r) (ht : 0 < t)
    (hb : verdict r t = some b) : Claim r (t*(3*r-1)) ↔ b = true := by
  unfold verdict at hb
  split at hb
  · contradiction
  next e =>
    rw [← Option.some.inj hb]
    split
    · exact odd_iff hr ht
    next h => rw [decide_eq_true_eq]; exact classified (by omega) ht e

/-- On the remaining inputs this is the full finite search. -/
def resolve (r t : ℕ) : Bool :=
  match verdict r t with
  | some b => b
  | none => Replace.evaluate r t

theorem uses_search {r t : ℕ} (h : t ∈ pending r) :
    resolve r t = Replace.evaluate r t := by
  rw [resolve,verdict_none.mpr h]

theorem resolve_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ resolve r t = true := by
  unfold resolve
  cases h : verdict r t with
  | none => exact Replace.exact_iff hr ht
  | some b => exact verdict_some hr ht h

theorem same {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    resolve r t = Ranges.resolve r t := by
  apply Bool.eq_iff_iff.mpr
  rw [← resolve_iff hr ht,← Ranges.resolve_iff hr ht]

private theorem quotient_pos {r d : ℕ} (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    0 < d/(3*r-1) := by
  have h := Nat.div_mul_cancel hm
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h',zero_mul] at h
  omega

theorem resolve_original {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    resolve r (d/(3*r-1)) = true := by
  rw [same hr (quotient_pos hd hm),Ranges.resolve_original hr hd hm]

theorem resolve_eventual {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Eventual r d ↔ resolve r (d/(3*r-1)) = true := by
  rw [same hr (quotient_pos hd hm),Ranges.resolve_eventual hr hd hm]

theorem resolve_sharp {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    resolve r t = true ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [same hr ht,Ranges.resolve_sharp hr ht]

theorem explicit_sharp {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (h : verdict r t = some true) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V :=
  (resolve_sharp hr ht).mp ((resolve_iff hr ht).mp ((verdict_some hr ht h).mpr rfl))

end E612.Odd.Reduced

/-! The exact size of the remaining inventory follows by counting its
columns. Only the four short columns are evaluated one rank at a time. -/
namespace E612.Odd.Reduced
open Finset

def stop (t : ℕ) : ℕ :=
  if t=4 then 64 else if t=5 then 507 else if t=6 then 380 else
  if t=7 then 3262 else if t=8 then 1799402 else if t=9 then 37475205 else 0

def ranks (t : ℕ) : Finset ℕ :=
  if t<10 then Ico 16 (stop t) else (Ico 13 53).filter (fun r => Strip.hole r t)

set_option maxHeartbeats 2000000 in
theorem mem_ranks {r t : ℕ} : r ∈ ranks t ↔ t ∈ pending r := by
  rw [mem_pending,ranks]
  unfold waiting low
  split
  · rw [mem_Ico]
    unfold Strip.hole
    unfold stop
    split_ifs <;> omega
  rw [mem_filter,mem_Ico]
  unfold Strip.hole
  omega

private def col (t : ℕ) := (ranks t) ×ˢ ({t} : Finset ℕ)
def entries := (range 14).biUnion col

theorem mem_entries {r t : ℕ} : (r,t) ∈ entries ↔ t ∈ pending r := by
  simp only [entries,mem_biUnion,col,mem_product,mem_singleton,mem_range,mem_ranks]
  constructor
  · rintro ⟨i,_,h,rfl⟩; exact h
  · intro h
    exact ⟨t,Nat.lt_succ_of_le (waiting_bounds (mem_pending.mp h)).2.2.2,h,rfl⟩

private def count (t : ℕ) := if t < 10 then stop t - 16 else (ranks t).card

private theorem col_size (t : ℕ) : (col t).card = count t := by
  rw [col,card_product,card_singleton,mul_one,count]
  split
  next h => rw [ranks,ite_eq_left h,Nat.card_Ico]
  rfl

set_option maxRecDepth 10000 in
theorem entries_count : entries.card = 39278801 := by
  have pairwise : (↑(range 14) : Set ℕ).PairwiseDisjoint col := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p hi hj
    simp only [col,mem_product,mem_singleton] at hi hj
    exact hn (hi.2.symm.trans hj.2)
  rw [entries,card_biUnion pairwise]
  simp only [col_size]
  decide +kernel

theorem pending_count : {p : ℕ × ℕ | p.2 ∈ pending p.1}.ncard = 39278801 := by
  have e : {p : ℕ × ℕ | p.2 ∈ pending p.1} = (↑entries : Set (ℕ × ℕ)) := by
    ext ⟨r,t⟩
    exact mem_entries.symm
  rw [e,Set.ncard_coe_finset,entries_count]

end E612.Odd.Reduced
