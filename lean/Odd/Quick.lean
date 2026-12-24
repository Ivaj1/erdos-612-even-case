import Odd.Blocks

/-! Direct recursions for checking long periods. The correctness theorems
reduce these Boolean checks to the same CRow and Increment as in Blocks. -/
namespace E612.Odd.Quick
open Finset

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f i

theorem sum_eq (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ i ∈ range k, f i := by
  induction k <;> simp [total,sum_range_succ, *]

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && all f i

theorem check {f : ℕ → Bool} {k : ℕ} (h : all f k = true) : ∀ i < k, f i = true := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [all,Bool.and_eq_true] at h
    exact Nat.forall_lt_succ_right.mpr ⟨ih h.2,h.1⟩

def amount (k p : ℕ) (T : Block) (i : ℕ) := total (ent p T i) k
def cost (r p : ℕ) (T : Block) := total (amount (2*r) p T) p

variable {r k p d j c : ℕ} {T B : Block}

theorem exact_cost : cost r p T = mass r p T := by
  unfold cost mass amount lsz
  simp only [sum_eq]

def cap (k p d j c : ℕ) (T : Block) : Prop :=
  (∃ u < k, u ≠ 0 ∧ u ≠ 1 ∧ 0 < ent p T 0 u) ∧
  (∃ u < k, u ≠ 0 ∧ 0 < ent p T (p-1) u) ∧ (∃ u < k, u ≠ 1 ∧ 0 < ent p T (p-1) u) ∧
  j+2 < p ∧ c < k ∧ 0 < ent p T (j+1) c ∧
  amount k p T j + amount k p T (j+1) + amount k p T (j+2)
    ≤ d + (ent p T j c + ent p T (j+1) c + ent p T (j+2) c)
instance (k p d j c : ℕ) (T : Block) : Decidable (cap k p d j c T) := by
  unfold cap; infer_instance

def valid (k p d j c : ℕ) (T : Block) : Bool :=
  decide (cap k p d j c T) &&
  all (fun i =>
    let a := amount k p T i
    let b := amount k p T (i+1)
    let e := amount k p T (i+2)
    all (fun z =>
      let x := ent p T i z
      let y := ent p T (i+1) z
      let w := ent p T (i+2) z
      y == 0 || (decide (d+(x+y+w) ≤ a+b+e) && decide (x < a))) k) p

theorem checked (h : valid k p d j c T = true) : CRow k p d j c T := by
  rw [valid,Bool.and_eq_true] at h
  have endpts := of_decide_eq_true h.1
  have pair (i) (hi : i < p) (z) (hz : z < k) (pos : 0 < ent p T (i+1) z) :=
    check (check h.2 i hi) z hz
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,amount,sum_eq] at pair
  simp only [cap,amount,sum_eq] at endpts
  refine ⟨?_,?_,endpts⟩
  · intro i hi z hz pos
    exact ((pair i hi z hz pos).resolve_left (by omega)).1
  · intro i hi z hz pos
    have hlt := ((pair i hi z hz pos).resolve_left (by omega)).2
    by_contra! hn
    have eq : (∑ u ∈ range k, ent p T i u) = ent p T i z := by
      apply sum_eq_single_of_mem z (mem_range.mpr hz)
      intro u hu hne
      exact Nat.eq_zero_of_le_zero (hn u (mem_range.mp hu) hne)
    exact hlt.ne eq.symm

def increases (k p d j c : ℕ) (B T : Block) : Bool :=
  decide (amount k p T j + amount k p T (j+1) + amount k p T (j+2) ≤
    d + (ent p T j c + ent p T (j+1) c + ent p T (j+2) c)) &&
  all (fun i => all (fun z =>
    if ent p B (i+1) z == 0 then ent p T (i+1) z == 0
    else decide (d + (ent p T i z + ent p T (i+1) z + ent p T (i+2) z) ≤
      amount k p T i + amount k p T (i+1) + amount k p T (i+2))) k) p

theorem increment (h : increases k p d j c B T = true) : Increment k p d j c B T := by
  rw [increases,Bool.and_eq_true] at h
  have he := of_decide_eq_true h.1
  simp only [amount,sum_eq] at he
  refine ⟨?_,he⟩
  intro i hi z hz
  have hh := check (check h.2 i hi) z hz
  simp only [beq_iff_eq,amount,sum_eq] at hh
  unfold lsz
  split at hh
  · simp only [beq_iff_eq] at hh
    omega
  · have := of_decide_eq_true hh
    omega

end E612.Odd.Quick
