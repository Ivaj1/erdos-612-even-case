import Odd.CatalogInventory
import Odd.ReservePlans
import Odd.ReserveBarrier
import Odd.CreditCases

/-! Evidence levels on the fixed v10 domain. The kernel validates the
twelve new individual witnesses. The R12 implications remain conditional. -/
namespace E612.Odd.Credit
open Progress (rule)
variable {r t : ℕ}

def first (t : ℕ) := if t=6 then 32 else 24
def waiting (r t : ℕ) := first t ≤ r ∧ r < Dilation.stop t
def boundary (t : ℕ) := if t=8 then 15655 else if t=9 then 139901 else 0
def unknown (r t : ℕ) := 129 ≤ r ∧ r < boundary t

instance (r t : ℕ) : Decidable (waiting r t) := by unfold waiting; infer_instance
instance (r t : ℕ) : Decidable (unknown r t) := by unfold unknown; infer_instance

theorem nested (h : unknown r t) : waiting r t := by
  unfold unknown boundary at h
  unfold waiting first Dilation.stop
  split_ifs at * <;> omega

theorem before (h : waiting r t) : Dilation.waiting r t := by
  unfold waiting first at h
  unfold Dilation.waiting
  split_ifs at h <;> omega

theorem explicit_iff (hr : 2 ≤ r) (ht : 0 < t) (done : ¬waiting r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases old : Catalog.waiting r t
  · refine ⟨Progress.necessary_rule hr ht,fun _ => ?_⟩
    obtain ⟨_,_,lo,hi⟩ := Dilation.waiting_bounds (Catalog.before old)
    unfold waiting first at done
    unfold Catalog.waiting Catalog.first at old
    interval_cases t <;> norm_num at done old
    · have : r=31 := by omega
      exact this.symm ▸ Table.Credit.case_31_6
    · have : r=23 := by omega
      exact this.symm ▸ Table.Credit.case_23_7
    · exact Table.Credit.cases_8 (by omega) (by omega)
    · exact Table.Credit.cases_9 (by omega) (by omega)
  exact Catalog.explicit_iff hr ht old

/-- Precisely the witness required for one externally evaluated position. -/
def Evidence (r t : ℕ) : Prop :=
  if r ≤ 128 ∨ t=6 ∨ t=7 then ∃ A, Catalog.Valid A r t
  else if t=8 then ∃ A R, Reserve.Valid Reserve.eight Link.base8 A R
  else ∃ A R, Reserve.Valid Reserve.nine Link.base9 A R

theorem conditional_iff (hr : 2 ≤ r) (ht : 0 < t) (done : ¬unknown r t)
    (cert : waiting r t → Evidence r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases h : waiting r t
  · refine ⟨Progress.necessary_rule hr ht,fun _ => ?_⟩
    have e := cert h
    obtain ⟨_,_,lo,hi⟩ := Dilation.waiting_bounds (before h)
    unfold Evidence at e
    unfold unknown boundary at done
    split_ifs at e
    · obtain ⟨_,ok⟩ := e
      exact Catalog.graph hr ht ok
    · subst t
      obtain ⟨_,_,ok⟩ := e
      exact Reserve.from8 ok (by norm_num at done;omega)
    · have et : t=9 := by omega
      subst t
      obtain ⟨_,_,ok⟩ := e
      exact Reserve.from9 ok (by norm_num at done;omega)
  exact explicit_iff hr ht h

open Finset
private def col (lo hi : ℕ → ℕ) (t : ℕ) :=
  Ico (lo t) (hi t) ×ˢ ({t} : Finset ℕ)

private theorem count (lo hi : ℕ → ℕ) (bound : ∀ t, 10 ≤ t → hi t = 0) :
    {p : ℕ × ℕ | lo p.2 ≤ p.1 ∧ p.1 < hi p.2}.ncard =
      ∑ t ∈ range 10, (hi t - lo t) := by
  have eq : {p : ℕ × ℕ | lo p.2 ≤ p.1 ∧ p.1 < hi p.2} =
      (↑((range 10).biUnion (col lo hi)) : Set (ℕ × ℕ)) := by
    ext ⟨x,t⟩
    simp only [Set.mem_ofPred_eq,mem_coe,mem_biUnion,mem_range,col,mem_product,mem_Ico,mem_singleton]
    constructor
    · intro h
      have ht : t < 10 := by by_contra! hn; have := bound t hn;omega
      exact ⟨t,ht,h,rfl⟩
    · rintro ⟨i,_,h,rfl⟩;exact h
  have pairwise : (↑(range 10) : Set ℕ).PairwiseDisjoint (col lo hi) := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p a b
    simp only [col,mem_product,mem_singleton] at a b
    exact hn (a.2.symm.trans b.2)
  rw [eq,Set.ncard_coe_finset,card_biUnion pairwise]
  simp only [col,card_product,card_singleton,mul_one,Nat.card_Ico]

set_option maxRecDepth 10000
theorem kernel_remaining : {p : ℕ × ℕ | waiting p.1 p.2}.ncard = 6906847 := by
  unfold waiting
  rw [count first Dilation.stop (by intro t ht;unfold Dilation.stop;split_ifs <;>omega)]
  decide +kernel

theorem unknown_count : {p : ℕ × ℕ | unknown p.1 p.2}.ncard = 155298 := by
  unfold unknown
  rw [count (fun _ => 129) boundary (by intro t ht;unfold boundary;split_ifs <;>omega)]
  decide +kernel

theorem evaluated_count :
    ({p : ℕ × ℕ | Dilation.waiting p.1 p.2} \ {p : ℕ × ℕ | unknown p.1 p.2}).ncard
      = 6751577 := by
  have sub : {p : ℕ × ℕ | unknown p.1 p.2} ⊆ {p : ℕ × ℕ | Dilation.waiting p.1 p.2} :=
    fun _ h => before (nested h)
  have eq : {p : ℕ × ℕ | Dilation.waiting p.1 p.2} = {p : ℕ × ℕ | p.2 ∈ Dilation.pending p.1} := by
    ext p; exact Dilation.mem_pending.symm
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub (by rw [eq];exact Dilation.finite_pending)
  rw [unknown_count,eq,Dilation.pending_count] at hc
  rw [eq]
  exact Nat.add_right_cancel hc

theorem external_count :
    ({p : ℕ × ℕ | waiting p.1 p.2} \ {p : ℕ × ℕ | unknown p.1 p.2}).ncard
      = 6751549 := by
  have sub : {p : ℕ × ℕ | unknown p.1 p.2} ⊆ {p : ℕ × ℕ | waiting p.1 p.2} :=
    fun _ h => nested h
  have fin : {p : ℕ × ℕ | waiting p.1 p.2}.Finite :=
    Dilation.finite_pending.subset fun _ h => Dilation.mem_pending.mpr (before h)
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub fin
  rw [unknown_count,kernel_remaining] at hc
  exact Nat.add_right_cancel hc

end E612.Odd.Credit
