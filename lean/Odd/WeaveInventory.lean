import Odd.CreditInventory
import Odd.WeaveCovered

/-! Classification on the fixed v10 domain. Only the witness premise
in conditional_iff is external. Unknown cells are excluded even there. -/
namespace E612.Odd.Weave
open Progress (rule)
variable {r t : ℕ}

def limit (t : ℕ) : ℕ :=
  if t=8 then 14061 else if t=9 then 103276 else Dilation.stop t
def waiting (r t : ℕ) := Credit.first t ≤ r ∧ r < limit t
def boundary (t : ℕ) := if t=8 then 14061 else if t=9 then 103276 else 0
def cut (_t : ℕ) := 193
def unknown (r t : ℕ) := cut t ≤ r ∧ r < boundary t

instance (r t : ℕ) : Decidable (waiting r t) := by unfold waiting; infer_instance
instance (r t : ℕ) : Decidable (unknown r t) := by unfold unknown; infer_instance

theorem nested (h : unknown r t) : waiting r t := by
  unfold unknown boundary cut at h
  unfold waiting Credit.first limit Dilation.stop
  split_ifs at * <;> omega

theorem before (h : waiting r t) : Dilation.waiting r t := by
  apply Credit.before
  unfold waiting limit Dilation.stop at h
  unfold Credit.waiting Dilation.stop
  split_ifs at * <;> omega

theorem explicit_iff (hr : 2 ≤ r) (ht : 0 < t) (done : ¬waiting r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases old : Credit.waiting r t
  · refine ⟨Progress.necessary_rule hr ht,fun _ => ?_⟩
    unfold waiting limit at done
    unfold Credit.waiting at old
    by_cases e : t=8
    · subst t
      exact interval8 (by norm_num at done; omega)
    by_cases f : t=9
    · subst t
      exact interval9 (by norm_num at done; omega)
    simp only [ite_eq_right e,ite_eq_right f] at done
    exact (done old).elim
  exact Credit.explicit_iff hr ht old

/-- Precisely the witness required for one externally evaluated position. -/
def Evidence (r t : ℕ) : Prop :=
  ∃ A, Catalog.Valid A r t

theorem conditional_iff (hr : 2 ≤ r) (ht : 0 < t) (_done : ¬unknown r t)
    (cert : waiting r t → Evidence r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases h : waiting r t
  · refine ⟨Progress.necessary_rule hr ht,fun _ => ?_⟩
    obtain ⟨_,ok⟩ := cert h
    exact Catalog.graph hr ht ok
  exact explicit_iff hr ht h

open Finset
private def column (lo hi : ℕ → ℕ) (t : ℕ) :=
  Ico (lo t) (hi t) ×ˢ ({t} : Finset ℕ)

private theorem countColumns (lo hi : ℕ → ℕ) (bound : ∀ t, 10 ≤ t → hi t = 0) :
    {p : ℕ × ℕ | lo p.2 ≤ p.1 ∧ p.1 < hi p.2}.ncard =
      ∑ t ∈ range 10, (hi t - lo t) := by
  have eq : {p : ℕ × ℕ | lo p.2 ≤ p.1 ∧ p.1 < hi p.2} =
      (↑((range 10).biUnion (column lo hi)) : Set (ℕ × ℕ)) := by
    ext ⟨x,t⟩
    simp only [Set.mem_ofPred_eq,mem_coe,mem_biUnion,mem_range,column,mem_product,mem_Ico,mem_singleton]
    constructor
    · intro h
      have ht : t < 10 := by by_contra! hn; have := bound t hn;omega
      exact ⟨t,ht,h,rfl⟩
    · rintro ⟨i,_,h,rfl⟩;exact h
  have pairwise : (↑(range 10) : Set ℕ).PairwiseDisjoint (column lo hi) := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p a b
    simp only [column,mem_product,mem_singleton] at a b
    exact hn (a.2.symm.trans b.2)
  rw [eq,Set.ncard_coe_finset,card_biUnion pairwise]
  simp only [column,card_product,card_singleton,mul_one,Nat.card_Ico]

set_option maxRecDepth 10000
theorem kernel_remaining : {p : ℕ × ℕ | waiting p.1 p.2}.ncard = 117593 := by
  unfold waiting
  rw [countColumns Credit.first limit (by intro t ht;unfold limit Dilation.stop;split_ifs <;>omega)]
  decide +kernel

theorem unknown_count : {p : ℕ × ℕ | unknown p.1 p.2}.ncard = 116951 := by
  unfold unknown
  rw [countColumns cut boundary (by intro t ht;unfold boundary;split_ifs <;>omega)]
  decide +kernel

theorem evaluated_count :
    ({p : ℕ × ℕ | Dilation.waiting p.1 p.2} \ {p : ℕ × ℕ | unknown p.1 p.2}).ncard
      = 6789924 := by
  have sub : {p : ℕ × ℕ | unknown p.1 p.2} ⊆ {p : ℕ × ℕ | Dilation.waiting p.1 p.2} :=
    fun _ h => before (nested h)
  have eq : {p : ℕ × ℕ | Dilation.waiting p.1 p.2} = {p : ℕ × ℕ | p.2 ∈ Dilation.pending p.1} := by
    ext p; exact Dilation.mem_pending.symm
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub (by rw [eq];exact Dilation.finite_pending)
  rw [unknown_count,eq,Dilation.pending_count] at hc
  rw [eq]
  exact Nat.add_right_cancel hc

theorem kernel_count :
    ({p : ℕ × ℕ | Dilation.waiting p.1 p.2} \ {p : ℕ × ℕ | waiting p.1 p.2}).ncard
      = 6789282 := by
  have sub : {p : ℕ × ℕ | waiting p.1 p.2} ⊆ {p : ℕ × ℕ | Dilation.waiting p.1 p.2} :=
    fun _ h => before h
  have eq : {p : ℕ × ℕ | Dilation.waiting p.1 p.2} = {p : ℕ × ℕ | p.2 ∈ Dilation.pending p.1} := by
    ext p; exact Dilation.mem_pending.symm
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub (by rw [eq];exact Dilation.finite_pending)
  rw [kernel_remaining,eq,Dilation.pending_count] at hc
  rw [eq]
  exact Nat.add_right_cancel hc

theorem external_count :
    ({p : ℕ × ℕ | waiting p.1 p.2} \ {p : ℕ × ℕ | unknown p.1 p.2}).ncard
      = 642 := by
  have sub : {p : ℕ × ℕ | unknown p.1 p.2} ⊆ {p : ℕ × ℕ | waiting p.1 p.2} :=
    fun _ h => nested h
  have fin : {p : ℕ × ℕ | waiting p.1 p.2}.Finite :=
    Dilation.finite_pending.subset fun _ h => Dilation.mem_pending.mpr (before h)
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub fin
  rw [unknown_count,kernel_remaining] at hc
  exact Nat.add_right_cancel hc

end E612.Odd.Weave
