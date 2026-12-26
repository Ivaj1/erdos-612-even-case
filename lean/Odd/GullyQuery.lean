import OddSlab
import Odd.GullyCertified
import Odd.GullySegments
import Odd.GullyC41T9
import Odd.GullyC45T8

/-! Three intervals of remaining external proofs in two columns. -/
namespace E612.Odd.Gully
open Progress (rule)
set_option maxHeartbeats 3200000
variable {r t d : ℕ}

def individual (r t : ℕ) :=
  (t=8 ∧ 46≤r ∧ r≤85) ∨ (t=9 ∧ 42≤r ∧ r≤192)
def blocks (r t : ℕ) := t=9 ∧ 199≤r ∧ r≤455
def remaining (r t : ℕ) := individual r t ∨ blocks r t

instance : Decidable (individual r t) := by unfold individual;infer_instance
instance : Decidable (blocks r t) := by unfold blocks;infer_instance
instance : Decidable (remaining r t) := by unfold remaining;infer_instance

theorem remaining_iff : remaining r t ↔
    (t=8 ∧ 46≤r ∧ r≤85) ∨ (t=9 ∧ 42≤r ∧ r≤192) ∨ (t=9 ∧ 199≤r ∧ r≤455) := by
  unfold remaining blocks individual;omega

theorem before (h : remaining r t) : Dilation.waiting r t := by
  apply Slab.before
  rw [remaining_iff] at h
  rw [Slab.remaining_iff]
  omega

theorem first8 : Claim 45 (8*(3*45-1)) :=
  Table.Broad.graph Table.Broad.checked45_8 (by decide) (by decide) rfl rfl rfl

theorem first9 : Claim 41 (9*(3*41-1)) :=
  Table.Broad.graph Table.Broad.checked41_9 (by decide) (by decide) rfl rfl rfl

theorem explicit_iff (hr : 2≤r) (ht : 0<t) (done : ¬remaining r t) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases old : Slab.remaining r t
  · refine ⟨Progress.necessary_rule hr ht,fun _ => ?_⟩
    rw [remaining_iff] at done
    rw [Slab.remaining_iff] at old
    rcases old with ⟨rfl,l,u⟩|⟨rfl,l,u⟩|⟨rfl,l,u⟩
    · rw [show r=45 by omega]
      exact first8
    · rw [show r=41 by omega]
      exact first9
    exact Cross.Strip.Slab.Gully.solved (by omega) (by omega) rfl
  exact Slab.explicit_iff hr ht old

inductive Source where
  | kernel (answer : Bool)
  | c11
  | block
  deriving DecidableEq, Repr

def lookup (r t : ℕ) : Source := by
  letI : Decidable (rule r t) := by unfold rule;infer_instance
  exact if individual r t then .c11 else if blocks r t then .block else .kernel (decide (rule r t))

theorem kernel_iff : (¬∃ b, lookup r t = .kernel b) ↔ remaining r t := by
  unfold remaining lookup
  split_ifs <;> simp_all

theorem kernel_answer (hr : 2 ≤ r) (ht : 0<t) {b : Bool} (k : lookup r t = .kernel b) :
    Claim r (t*(3*r-1)) ↔ b=true := by
  rw [explicit_iff hr ht (fun h => (kernel_iff.mpr h) ⟨b,k⟩)]
  unfold lookup at k
  split_ifs at k
  injection k with e
  let : Decidable (rule r t) := by unfold rule;infer_instance
  rw [←e,decide_eq_true_eq]

theorem block_count : {p : ℕ × ℕ | blocks p.1 p.2}.ncard = 257 := by
  have eq : {p : ℕ × ℕ | blocks p.1 p.2} =
      (↑(Finset.Icc 199 455 ×ˢ ({9} : Finset ℕ)) : Set (ℕ × ℕ)) := by
    ext ⟨r,t⟩
    simp only [Set.mem_ofPred,Finset.mem_coe,Finset.mem_product,Finset.mem_Icc,Finset.mem_singleton,blocks];tauto
  rw [eq,Set.ncard_coe_finset,Finset.card_product,Finset.card_singleton,Nat.card_Icc]

open Finset in
theorem individual_count : {p : ℕ × ℕ | individual p.1 p.2}.ncard = 191 := by
  let col (t l u : ℕ) := Icc l u ×ˢ ({t} : Finset ℕ)
  have eq : {p : ℕ × ℕ | individual p.1 p.2} =
      (↑(col 8 46 85 ∪ col 9 42 192) : Set (ℕ × ℕ)) := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred,mem_coe,mem_union,mem_product,mem_Icc,mem_singleton,individual,col]
    tauto
  rw [eq,Set.ncard_coe_finset]
  unfold col
  decide +kernel

theorem total_count : {p : ℕ × ℕ | remaining p.1 p.2}.ncard = 448 := by
  have dis : Disjoint {p : ℕ × ℕ | individual p.1 p.2} {p : ℕ × ℕ | blocks p.1 p.2} := by
    rw [Set.disjoint_left];rintro ⟨r,t⟩ a b
    simp only [Set.mem_ofPred,individual,blocks] at a b
    omega
  have fin : {p : ℕ × ℕ | remaining p.1 p.2}.Finite :=
    Dilation.finite_pending.subset fun _ h => Dilation.mem_pending.mpr (before h)
  change ({p : ℕ × ℕ | individual p.1 p.2} ∪ {p : ℕ × ℕ | blocks p.1 p.2}).ncard = _
  rw [Set.ncard_union_eq dis (fin.subset fun _ h => Or.inl h)
    (fin.subset fun _ h => Or.inr h),individual_count,block_count]

theorem kernel_count :
    ({p : ℕ × ℕ | Dilation.waiting p.1 p.2} \ {p : ℕ × ℕ | remaining p.1 p.2}).ncard
      = 6906427 := by
  have sub : {p : ℕ × ℕ | remaining p.1 p.2} ⊆ {p : ℕ × ℕ | Dilation.waiting p.1 p.2} :=
    fun _ h => before h
  have eq : {p : ℕ × ℕ | Dilation.waiting p.1 p.2} = {p : ℕ × ℕ | p.2 ∈ Dilation.pending p.1} := by
    ext p; exact Dilation.mem_pending.symm
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub (by rw [eq];exact Dilation.finite_pending)
  rw [total_count,eq,Dilation.pending_count] at hc
  rw [eq]
  exact Nat.add_right_cancel hc

structure Pending : Prop where
  c11 : ∀ {r t}, individual r t → Rim.Evidence r t
  grid : ∀ v ∈ Cross.Strip.intervals, 199 ≤ v.1 → v.1 ≤ 455 → ∃ G, Cross.Strip.Block v.1 v.2 G

theorem pending_iff (hr : 2≤r) (ht : 0<t) (c : Pending) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  by_cases e : remaining r t
  · refine ⟨Progress.necessary_rule hr ht,fun _ => ?_⟩
    rcases e with k|⟨rfl,l,u⟩
    · have old : Atlas.individual r t := by
        unfold individual at k
        unfold Atlas.individual;omega
      exact Cross.c11_answer hr ht (Atlas.small_iff.mpr old).1 (c.c11 k)
    obtain ⟨v,hv,a,b,d⟩ := Cross.Strip.covered (by omega : 193≤r) (by omega : r<1600)
    have split : Cross.Strip.intervals.all
        (fun pair => decide (pair.2 < 199 ∨ 199 ≤ pair.1)) = true := by decide +kernel
    have cut := of_decide_eq_true (List.all_eq_true.mp split v hv)
    obtain ⟨_,h⟩ := c.grid v hv (by omega) (by omega)
    exact h.claim a b d rfl
  exact explicit_iff hr ht e

theorem segmented_pending :
    Pending ↔
      (∀ {r t}, individual r t → Rim.Evidence r t) ∧
      (∀ v ∈ Cross.Strip.intervals, 199 ≤ v.1 → v.1 ≤ 455 →
        ∃ G, Cross.Strip.Slab.Gully.Segmented v.1 v.2 G) := by
  have ordered : ∀ v ∈ Cross.Strip.intervals, v.1 ≤ v.2 := by
    have e : Cross.Strip.intervals.all (fun v => decide (v.1≤v.2)) = true := by decide +kernel
    exact fun v h => of_decide_eq_true (List.all_eq_true.mp e v h)
  constructor
  · intro c
    refine ⟨c.c11,?_⟩
    intro v hv l h
    obtain ⟨G,g⟩ := c.grid v hv l h
    exact ⟨G,(Cross.Strip.Slab.Gully.segmented_iff (by omega) (ordered v hv)).mp g⟩
  rintro ⟨c,r⟩
  refine ⟨c,?_⟩
  intro v hv l h
  obtain ⟨G,g⟩ := r v hv l h
  exact ⟨G,(Cross.Strip.Slab.Gully.segmented_iff (by omega) (ordered v hv)).mpr g⟩

end E612.Odd.Gully
