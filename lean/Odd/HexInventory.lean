import Odd.HexPlans
import Odd.SeventeenT5
import Odd.SeventeenT6
import Odd.SeventeenT7
import Odd.SeventeenT8
import Odd.SeventeenT9
import OddDischarge

/-! The v8 inventory. Every newly settled pair is positive.
The previous small-rank exceptions and all negative witnesses are retained. -/
namespace E612.Odd.Hex
open Progress (rule)
variable {r t d : ℕ}

theorem seventeen {t : ℕ} (ht : 5 ≤ t) (top : t ≤ 9) :
    Claim 17 (t*(3*17-1)) := by
  interval_cases t
  · exact rank17_5
  · exact rank17_6
  · exact rank17_7
  · exact rank17_8
  · exact rank17_9

def stop (t : ℕ) : ℕ :=
  if t=5 then 128 else if t=6 then 140 else if t=7 then 757 else
  if t=8 then 633137 else if t=9 then 8424353 else 0

def waiting (r t : ℕ) : Prop := 18 ≤ r ∧ r < stop t

instance (r t : ℕ) : Decidable (waiting r t) := by unfold waiting; infer_instance

theorem waiting_bounds {r t : ℕ} (h : waiting r t) :
    18 ≤ r ∧ r < 8424353 ∧ 5 ≤ t ∧ t ≤ 9 := by
  unfold waiting stop at h
  split_ifs at h <;> omega

def pending (r : ℕ) := (List.range 10).filter fun t => decide (waiting r t)

theorem mem_pending {r t : ℕ} : t ∈ pending r ↔ waiting r t := by
  rw [pending,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (waiting_bounds h).2.2.2,h⟩⟩

theorem finite_pending : {p : ℕ × ℕ | p.2 ∈ pending p.1}.Finite := by
  apply ((Set.finite_Icc (18:ℕ) 8424352).prod (Set.finite_Icc (5:ℕ) 9)).subset
  intro p h
  have := waiting_bounds (mem_pending.mp (show p.2 ∈ pending p.1 from h))
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩


theorem before (h : waiting r t) : Progress.waiting r t := by
  unfold waiting stop at h
  unfold Progress.waiting Progress.stop
  split_ifs at * <;> omega

theorem gain (old : Progress.waiting r t) (done : ¬waiting r t) :
    Claim r (t*(3*r-1)) := by
  have b := Progress.waiting_bounds old
  by_cases h : r=17
  · subst r
    exact seventeen b.2.2.1 b.2.2.2
  unfold Progress.waiting Progress.stop at old
  unfold waiting stop at done
  have q : (t=8 ∧ 633137 ≤ r) ∨ (t=9 ∧ 8424353 ≤ r) := by
    split_ifs at * <;> omega
  rcases q with ⟨rfl,hr⟩|⟨rfl,hr⟩
  · exact eight hr
  exact nine hr

theorem explicit_iff (hr : 2 ≤ r) (ht : 0 < t) (done : ¬waiting r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases old : Progress.waiting r t
  · exact ⟨Progress.necessary_rule hr ht,fun _ => gain old done⟩
  exact Progress.explicit_iff hr ht old

theorem large_iff (hr : 8424353 ≤ r) (ht : 0 < t) :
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
def ranks (t : ℕ) : Finset ℕ := Ico 18 (stop t)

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

private theorem col_size (t : ℕ) : (col t).card = stop t - 18 := by
  rw [col,card_product,card_singleton,mul_one,ranks,Nat.card_Ico]

set_option maxRecDepth 10000 in
theorem entries_count : entries.card = 9058425 := by
  have pairwise : (↑(range 10) : Set ℕ).PairwiseDisjoint col := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p hi hj
    simp only [col,mem_product,mem_singleton] at hi hj
    exact hn (hi.2.symm.trans hj.2)
  rw [entries,card_biUnion pairwise]
  simp only [col_size]
  decide +kernel

theorem pending_count : {p : ℕ × ℕ | p.2 ∈ pending p.1}.ncard = 9058425 := by
  have e : {p : ℕ × ℕ | p.2 ∈ pending p.1} = (↑entries : Set (ℕ × ℕ)) := by
    ext ⟨r,t⟩
    exact mem_entries.symm
  rw [e,Set.ncard_coe_finset,entries_count]


theorem solved_count :
    ({p : ℕ × ℕ | p.2 ∈ Progress.pending p.1} \ {p : ℕ × ℕ | p.2 ∈ pending p.1}).ncard
      = 4523790 := by
  have sub : {p : ℕ × ℕ | p.2 ∈ pending p.1} ⊆ {p : ℕ × ℕ | p.2 ∈ Progress.pending p.1} :=
    fun _ h => Progress.mem_pending.mpr (before (mem_pending.mp h))
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub Progress.finite_pending
  rw [Progress.pending_count,pending_count] at eq
  exact Nat.add_right_cancel eq

end E612.Odd.Hex
