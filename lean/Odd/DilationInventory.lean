import Odd.ShearInventory
import Odd.EighteenT6
import Odd.EighteenT7
import Odd.EighteenT8
import Odd.EighteenT9
import Odd.ReturnT5Plan
import Odd.ReturnT6Plan
import Odd.ReturnT7Plan

/-! All multipliers through five, two further uniform tails and the
exact residual set. No monotonicity assumption is made. -/
namespace E612.Odd.Dilation
open Progress (rule)
variable {r t d : ℕ}

def stop (t : ℕ) : ℕ :=
  if t=6 then 81 else if t=7 then 279 else
  if t=8 then 462872 else if t=9 then 6443719 else 0

def waiting (r t : ℕ) : Prop := 19 ≤ r ∧ r < stop t

instance (r t : ℕ) : Decidable (waiting r t) := by unfold waiting; infer_instance

theorem waiting_bounds {r t : ℕ} (h : waiting r t) :
    19 ≤ r ∧ r < 6443719 ∧ 6 ≤ t ∧ t ≤ 9 := by
  unfold waiting stop at h
  split_ifs at h <;> omega

def pending (r : ℕ) := (List.range 10).filter fun t => decide (waiting r t)

theorem mem_pending {r t : ℕ} : t ∈ pending r ↔ waiting r t := by
  rw [pending,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (waiting_bounds h).2.2.2,h⟩⟩

theorem finite_pending : {p : ℕ × ℕ | p.2 ∈ pending p.1}.Finite := by
  apply ((Set.finite_Icc (19:ℕ) 6443718).prod (Set.finite_Icc (6:ℕ) 9)).subset
  intro p h
  have := waiting_bounds (mem_pending.mp (show p.2 ∈ pending p.1 from h))
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩


theorem before (h : waiting r t) : Shear.waiting r t := by
  unfold waiting stop at h
  unfold Shear.waiting Shear.stop
  split_ifs at * <;> omega

theorem gain (old : Shear.waiting r t) (done : ¬waiting r t) :
    Claim r (t*(3*r-1)) := by
  obtain ⟨_,_,lo,hi⟩ := Shear.waiting_bounds old
  unfold Shear.waiting Shear.stop at old
  unfold waiting stop at done
  by_cases small : r=18
  · subst r
    interval_cases t
    · exact ReturnT5.from18 (by decide)
    · exact rank18_6
    · exact rank18_7
    · exact rank18_8
    · exact rank18_9
  interval_cases t <;> norm_num at old done <;> try omega
  · exact ReturnT5.from18 (by omega)
  · exact ReturnT6.tailRule (by omega)
  · exact ReturnT7.tailRule (by omega)

theorem explicit_iff (hr : 2 ≤ r) (ht : 0 < t) (done : ¬waiting r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases old : Shear.waiting r t
  · exact ⟨Progress.necessary_rule hr ht,fun _ => gain old done⟩
  exact Shear.explicit_iff hr ht old

theorem through_five (hr : 2 ≤ r) (ht : 1 ≤ t) (small : t ≤ 5) :
    Claim r (t*(3*r-1)) :=
  (explicit_iff hr ht (fun h => by have := waiting_bounds h;omega)).mpr (.inr (.inl (by omega)))

theorem through_eighteen (hr : 2 ≤ r) (hi : r ≤ 18) (ht : 1 ≤ t) :
    Claim r (t*(3*r-1)) ↔ rule r t :=
  explicit_iff hr ht (fun h => by have := waiting_bounds h;omega)

theorem large_iff (hr : 6443719 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ t ≤ 9 := by
  rw [explicit_iff (by omega) ht (fun h => by have := waiting_bounds h; omega),Progress.rule]
  omega

private theorem quotient_pos {r d : ℕ} (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    0 < d/(3*r-1) := by
  have h := Nat.div_mul_cancel hm
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h',zero_mul] at h
  omega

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
    · exact ⟨Progress.necessary_rule hr ht,fun _ => enough r t e⟩
    exact explicit_iff hr ht e

theorem explicit_original (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d)
    (done : ¬waiting r (d/(3*r-1))) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔ rule r (d/(3*r-1)) := by
  rw [Progress.resolve_original hr hd hm,← Progress.resolve_iff hr (quotient_pos hd hm),
    explicit_iff hr (quotient_pos hd hm) done]

theorem explicit_eventual (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d)
    (done : ¬waiting r (d/(3*r-1))) :
    Eventual r d ↔ rule r (d/(3*r-1)) := by
  rw [Progress.resolve_eventual hr hd hm,← Progress.resolve_iff hr (quotient_pos hd hm),
    explicit_iff hr (quotient_pos hd hm) done]


def verdict (r t : ℕ) : Option Bool :=
  if waiting r t then none else some (decide (r=2 ∨ t ≤ 9 ∨ (t=10 ∧ (r ≤ 9 ∨ r=12)) ∨
    (t=11 ∧ r ≤ 15) ∨ (r ≤ 7 ∧ t ≤ 13) ∨ (r ≤ 6 ∧ t ≤ 14) ∨ (r ≤ 4 ∧ t ≤ 16) ∨
    (r ≤ 3 ∧ t ≤ 21)))

theorem verdict_none : verdict r t = none ↔ t ∈ pending r := by
  rw [mem_pending]
  by_cases h : waiting r t <;> simp [verdict,h]

theorem verdict_some {b : Bool} (hr : 2 ≤ r) (ht : 0 < t)
    (hb : verdict r t = some b) : Claim r (t*(3*r-1)) ↔ b = true := by
  unfold verdict at hb
  split at hb
  · contradiction
  next h =>
    rw [← Option.some.inj hb,decide_eq_true_eq,explicit_iff hr ht h]
    rfl

open Finset
def ranks (t : ℕ) : Finset ℕ := Ico 19 (stop t)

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

private theorem col_size (t : ℕ) : (col t).card = stop t - 19 := by
  rw [col,card_product,card_singleton,mul_one,ranks,Nat.card_Ico]

set_option maxRecDepth 10000 in
theorem entries_count : entries.card = 6906875 := by
  have pairwise : (↑(range 10) : Set ℕ).PairwiseDisjoint col := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p hi hj
    simp only [col,mem_product,mem_singleton] at hi hj
    exact hn (hi.2.symm.trans hj.2)
  rw [entries,card_biUnion pairwise]
  simp only [col_size]
  decide +kernel

theorem pending_count : {p : ℕ × ℕ | p.2 ∈ pending p.1}.ncard = 6906875 := by
  have e : {p : ℕ × ℕ | p.2 ∈ pending p.1} = (↑entries : Set (ℕ × ℕ)) := by
    ext ⟨r,t⟩
    exact mem_entries.symm
  rw [e,Set.ncard_coe_finset,entries_count]


theorem solved_count :
    ({p : ℕ × ℕ | p.2 ∈ Shear.pending p.1} \ {p : ℕ × ℕ | p.2 ∈ pending p.1}).ncard
      = 377 := by
  have sub : {p : ℕ × ℕ | p.2 ∈ pending p.1} ⊆ {p : ℕ × ℕ | p.2 ∈ Shear.pending p.1} :=
    fun _ h => Shear.mem_pending.mpr (before (mem_pending.mp h))
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub Shear.finite_pending
  rw [Shear.pending_count,pending_count] at eq
  exact Nat.add_right_cancel eq

end E612.Odd.Dilation
