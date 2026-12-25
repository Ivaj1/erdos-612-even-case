import Odd.SixteenT5
import Odd.SixteenT6
import Odd.SixteenT7
import Odd.SixteenT8
import Odd.SixteenT9
import OddReduced
import Odd.ExplicitRule
import Odd.JointLimits
import Odd.PaletteTest
import Odd.JointEight
import Odd.JointNine
import Odd.Upper
import Odd.HalfT4Table
import Odd.HalfT5Edge
import Odd.HalfT6Edge
import Odd.HalfT7Edge
import Odd.FourDirect16
import Odd.FourDirect25
import Odd.FourDirect31
import Odd.FourDirect36

/-! The exceptions at 13, 14 and 15 and a finite list of five intervals.
The total decision procedure is separate from the explicit classification. -/
namespace E612.Odd.Progress

theorem four {r : ℕ} (hr : 16 ≤ r) : Claim r (4*(3*r-1)) := by
  by_cases e : 40 ≤ r
  · exact HalfT4.tail e
  have : r ≤ 39 := by omega
  interval_cases r
  · exact direct16
  · exact direct17
  · exact direct18
  · exact direct19
  · exact direct20
  · exact direct21
  · exact direct22
  · exact direct23
  · exact direct24
  · exact direct25
  · exact direct26
  · exact direct27
  · exact direct28
  · exact direct29
  · exact direct30
  · exact direct31
  · exact direct32
  · exact direct33
  · exact direct34
  · exact direct35
  · exact direct36
  · exact direct37
  · exact direct38
  · exact direct39

theorem first_seven {r t : ℕ} (hr : 757 ≤ r) (ht : 0 < t) (top : t ≤ 7) :
    Claim r (t*(3*r-1)) := by
  by_cases small : t ≤ 3
  · apply (Reduced.classified (r:=r) (by omega) ht _).mpr (by omega)
    unfold Reduced.waiting Reduced.low Strip.hole
    omega
  rcases (show t=4 ∨ t=5 ∨ t=6 ∨ t=7 by omega) with rfl|rfl|rfl|rfl
  · exact four (by omega)
  · exact HalfT5.reduced (by omega)
  · exact HalfT6.reduced (by omega)
  · exact HalfT7.reduced hr

theorem first_eight {r t : ℕ} (hr : 948168 ≤ r) (ht : 0 < t) (top : t ≤ 8) :
    Claim r (t*(3*r-1)) := by
  by_cases e : t=8
  · subst t
    exact Joint.eight hr
  exact first_seven (by omega) ht (by omega)

theorem first_nine {r t : ℕ} (hr : 12633107 ≤ r) (ht : 0 < t) (top : t ≤ 9) :
    Claim r (t*(3*r-1)) := by
  by_cases e : t=9
  · subst t
    exact Joint.nine hr
  exact first_eight (by omega) ht (by omega)

theorem large_iff {r t : ℕ} (hr : 12633107 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ t ≤ 9 := by
  refine ⟨fun h => ?_,first_nine hr ht⟩
  by_contra! e
  exact Strip.rank_false_from_53 (by omega) e h

theorem large_except_nine {r t : ℕ} (hr : 948168 ≤ r) (ht : 0 < t) (hne : t ≠ 9) :
    Claim r (t*(3*r-1)) ↔ t ≤ 8 := by
  refine ⟨fun h => ?_,first_eight hr ht⟩
  by_contra! e
  exact Strip.rank_false_from_53 (by omega) (by omega) h

theorem large_degree {r d : ℕ} (hr : 12633107 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Claim r d ↔ d ≤ 9*(3*r-1) := by
  obtain ⟨t,rfl⟩ := hm
  have ht : 0 < t := by by_contra! h; rw [show t=0 by omega,mul_zero] at hd; omega
  rw [mul_comm (3*r-1) t,large_iff hr ht,mul_le_mul_iff_left₀ (show 0 < 3*r-1 by omega)]

/-- Classification for all sufficiently large ranks, stated for graphs. -/
theorem large_asymptotic {r d : ℕ} (hr : 12633107 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔ d ≤ 9*(3*r-1) :=
  (eventual_iff (r:=r) (d:=d) (by omega)).trans (large_degree hr hd hm)

theorem sixteen {t : ℕ} (ht : 5 ≤ t) (top : t ≤ 9) :
    Claim 16 (t*(3*16-1)) := by
  interval_cases t
  · exact rank16_5
  · exact rank16_6
  · exact rank16_7
  · exact rank16_8
  · exact rank16_9

def stop (t : ℕ) : ℕ :=
  if t=5 then 128 else if t=6 then 140 else if t=7 then 757 else
  if t=8 then 948168 else if t=9 then 12633107 else 0

def waiting (r t : ℕ) : Prop := 17 ≤ r ∧ r < stop t

instance (r t : ℕ) : Decidable (waiting r t) := by unfold waiting; infer_instance

/-- Explicit classification outside the five residual intervals. -/
theorem classified {r t : ℕ} (hr : 13 ≤ r) (ht : 0 < t) (e : ¬waiting r t) :
    Claim r (t*(3*r-1)) ↔ t ≤ 9 ∨ (r ≤ 15 ∧ t = 11) := by
  by_cases high : 10 ≤ t
  · rw [upper hr high]
    omega
  have small : t ≤ 9 := by omega
  refine iff_of_true ?_ (.inl small)
  by_cases old : ¬Reduced.waiting r t
  · exact (Reduced.classified hr ht old).mpr small
  unfold Reduced.waiting Reduced.low Strip.hole at old
  have lo : 16 ≤ r := by omega
  by_cases first : r=16 ∧ 5 ≤ t
  · obtain ⟨rfl,atleast⟩ := first
    exact sixteen atleast small
  unfold waiting stop at e
  rcases (show t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact four lo
  · exact HalfT5.reduced (by norm_num at e; omega)
  · exact HalfT6.reduced (by norm_num at e; omega)
  · exact HalfT7.reduced (by norm_num at e; omega)
  · exact Joint.eight (by norm_num at e; omega)
  · exact Joint.nine (by norm_num at e; omega)

theorem waiting_bounds {r t : ℕ} (h : waiting r t) :
    17 ≤ r ∧ r < 12633107 ∧ 5 ≤ t ∧ t ≤ 9 := by
  unfold waiting stop at h
  split_ifs at h <;> omega

def pending (r : ℕ) := (List.range 10).filter fun t => decide (waiting r t)

theorem mem_pending {r t : ℕ} : t ∈ pending r ↔ waiting r t := by
  rw [pending,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (waiting_bounds h).2.2.2,h⟩⟩

theorem finite_pending : {p : ℕ × ℕ | p.2 ∈ pending p.1}.Finite := by
  apply ((Set.finite_Icc (17:ℕ) 12633106).prod (Set.finite_Icc (5:ℕ) 9)).subset
  intro p h
  have := waiting_bounds (mem_pending.mp (show p.2 ∈ pending p.1 from h))
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- No finite state search is entered by this function. -/
def verdict (r t : ℕ) : Option Bool :=
  if waiting r t then none else some (if r ≤ 12 then answer r t else decide (t ≤ 9 ∨ (r ≤ 15 ∧ t = 11)))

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
  | none => Palette.evaluate r t

theorem uses_search {r t : ℕ} (h : t ∈ pending r) :
    resolve r t = Palette.evaluate r t := by
  rw [resolve,verdict_none.mpr h]

theorem resolve_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ resolve r t = true := by
  unfold resolve
  cases h : verdict r t with
  | none => exact Palette.evaluate_iff hr ht
  | some b => exact verdict_some hr ht h

theorem same {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    resolve r t = Reduced.resolve r t := by
  apply Bool.eq_iff_iff.mpr
  rw [← resolve_iff hr ht,← Reduced.resolve_iff hr ht]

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
  rw [same hr (quotient_pos hd hm),Reduced.resolve_original hr hd hm]

theorem resolve_eventual {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Eventual r d ↔ resolve r (d/(3*r-1)) = true := by
  rw [same hr (quotient_pos hd hm),Reduced.resolve_eventual hr hd hm]

theorem resolve_sharp {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    resolve r t = true ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [same hr ht,Reduced.resolve_sharp hr ht]

theorem explicit_sharp {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (h : verdict r t = some true) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V :=
  (resolve_sharp hr ht).mp ((resolve_iff hr ht).mp ((verdict_some hr ht h).mpr rfl))

end E612.Odd.Progress

/-! The exact size of the remaining inventory follows by counting its
columns. The lengths suffice, without evaluating any of the points. -/
namespace E612.Odd.Progress
open Finset

def ranks (t : ℕ) : Finset ℕ := Ico 17 (stop t)

theorem mem_ranks {r t : ℕ} : r ∈ ranks t ↔ t ∈ pending r := by
  rw [mem_pending,ranks,mem_Ico]
  rfl

private def col (t : ℕ) := (ranks t) ×ˢ ({t} : Finset ℕ)
def entries := (range 10).biUnion col

theorem mem_entries {r t : ℕ} : (r,t) ∈ entries ↔ t ∈ pending r := by
  simp only [entries,mem_biUnion,col,mem_product,mem_singleton,mem_range,mem_ranks]
  constructor
  · rintro ⟨i,_,h,rfl⟩; exact h
  · intro h
    exact ⟨t,Nat.lt_succ_of_le (waiting_bounds (mem_pending.mp h)).2.2.2,h,rfl⟩

private theorem col_size (t : ℕ) : (col t).card = stop t - 17 := by
  rw [col,card_product,card_singleton,mul_one,ranks,Nat.card_Ico]

set_option maxRecDepth 10000 in
theorem entries_count : entries.card = 13582215 := by
  have pairwise : (↑(range 10) : Set ℕ).PairwiseDisjoint col := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p hi hj
    simp only [col,mem_product,mem_singleton] at hi hj
    exact hn (hi.2.symm.trans hj.2)
  rw [entries,card_biUnion pairwise]
  simp only [col_size]
  decide +kernel

theorem pending_count : {p : ℕ × ℕ | p.2 ∈ pending p.1}.ncard = 13582215 := by
  have e : {p : ℕ × ℕ | p.2 ∈ pending p.1} = (↑entries : Set (ℕ × ℕ)) := by
    ext ⟨r,t⟩
    exact mem_entries.symm
  rw [e,Set.ncard_coe_finset,entries_count]

end E612.Odd.Progress

namespace E612.Odd.Progress
variable {r t d : ℕ}

/-- One explicit formula for all pairs outside the residual columns. -/
theorem explicit_iff (hr : 2 ≤ r) (ht : 0 < t) (done : ¬ waiting r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases e : r ≤ 12
  · exact initial hr e ht
  rw [classified (by omega) ht done, rule]
  omega

/-- This implication has no exceptions or unevaluated inputs. -/
theorem necessary_rule (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) → rule r t := by
  by_cases h : waiting r t
  · exact fun _ => .inr (.inl (waiting_bounds h).2.2.2)
  exact (explicit_iff hr ht h).mp

/-- Settling the formula reduces precisely to proving the residual positive cases. -/
theorem remaining_iff :
    (∀ r t : ℕ, 2 ≤ r → 0 < t → (Claim r (t*(3*r-1)) ↔ rule r t)) ↔
    (∀ r t : ℕ, waiting r t → Claim r (t*(3*r-1))) := by
  constructor
  · intro complete r t e
    have := waiting_bounds e
    exact (complete r t (by omega) (by omega)).mpr (.inr (.inl this.2.2.2))
  · intro enough r t hr ht
    by_cases e : waiting r t
    · exact ⟨necessary_rule hr ht,fun _ => enough r t e⟩
    exact explicit_iff hr ht e

theorem explicit_original (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d)
    (done : ¬waiting r (d/(3*r-1))) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔ rule r (d/(3*r-1)) := by
  rw [resolve_original hr hd hm,← resolve_iff hr (quotient_pos hd hm),
    explicit_iff hr (quotient_pos hd hm) done]

theorem explicit_eventual (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d)
    (done : ¬waiting r (d/(3*r-1))) :
    Eventual r d ↔ rule r (d/(3*r-1)) := by
  rw [resolve_eventual hr hd hm,← resolve_iff hr (quotient_pos hd hm),
    explicit_iff hr (quotient_pos hd hm) done]

end E612.Odd.Progress

namespace E612.Odd.Progress

theorem before {r t : ℕ} (p : t ∈ pending r) : t ∈ Reduced.pending r := by
  rw [mem_pending,waiting,stop] at p
  apply Reduced.mem_pending.mpr
  left
  unfold Reduced.low
  split_ifs at p <;> omega

theorem solved_count :
    ({p : ℕ × ℕ | p.2 ∈ Reduced.pending p.1} \ {p : ℕ × ℕ | p.2 ∈ pending p.1}).ncard
      = 25696586 := by
  have sub : {p : ℕ × ℕ | p.2 ∈ pending p.1} ⊆ {p : ℕ × ℕ | p.2 ∈ Reduced.pending p.1} :=
    fun _ h => before h
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub Reduced.finite_pending
  rw [Reduced.pending_count,pending_count] at eq
  exact Nat.add_right_cancel eq

theorem up_to_four {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (small : t ≤ 4) :
    Claim r (t*(3*r-1)) := by
  have done : ¬waiting r t := by
    intro h
    have := waiting_bounds h
    omega
  exact (explicit_iff hr ht done).mpr (.inr (.inl (by omega)))

theorem sixteen_iff {t : ℕ} (ht : 0 < t) : Claim 16 (t*(3*16-1)) ↔ t ≤ 9 := by
  rw [explicit_iff (by decide) ht (by unfold waiting; omega),rule]
  omega

end E612.Odd.Progress
