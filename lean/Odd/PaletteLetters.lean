import Odd.PaletteArithmetic

/-! A letter consists of a size and a bound on a single colour class.
Clipping each individual class to d keeps the lower bound on degrees. -/
namespace E612.Odd.Palette
open Finset
variable {a b c d i j k m p u w : ℕ}

abbrev Letter (d : ℕ) := Fin (2*d+1) × Fin (d+1)
def cell (B : Letter d) := part B.1.val B.2.val
def mass (k : ℕ) (B : Letter d) := ∑ i ∈ range k, cell B i
def rest (k : ℕ) (f : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range k, if i=j then 0 else f i
def others (k : ℕ) (B : Letter d) := rest k (cell B)
def Legal (k : ℕ) (A B C : Letter d) : Prop :=
  0 < cell B 0 ∧ ∀ i < k, 0 < cell B i →
    d ≤ others k A (k-1-i) + others k B i + others k C (k-1-i)

instance (k : ℕ) (A B C : Letter d) : Decidable (Legal k A B C) := by
  unfold Legal; infer_instance

theorem rest_add {f : ℕ → ℕ} (h : j < k) : rest k f j + f j = ∑ i ∈ range k, f i := by
  unfold rest
  rw [← sum_erase_add _ f (mem_range.mpr h),
    ← sum_erase_add _ (fun i => if i=j then 0 else f i) (mem_range.mpr h),ite_eq_left rfl,add_zero]
  congr 1
  exact sum_congr rfl fun _ hi => ite_eq_right (ne_of_mem_erase hi)

theorem cap_add (A B A' B' : ℕ) (x : min d A ≤ A') (y : min d B ≤ B') :
    min d (A+B) ≤ A'+B' := by omega

theorem cap_rest (d k : ℕ) {f g : ℕ → ℕ} (h : ∀ i, min d (f i) ≤ g i) (j : ℕ) :
    min d (rest k f j) ≤ rest k g j := by
  unfold rest
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    apply cap_add _ _ _ _ ih
    by_cases e : k=j
    · simp [e]
    · simpa [e] using h k

def shrink (b u d : ℕ) := if u ≤ d then b else min b (d+(b-u))
def code (b u d : ℕ) : Letter d :=
  (⟨min (2*d) (shrink b u d),Nat.lt_succ_of_le (min_le_left _ _)⟩,
    ⟨min d u,Nat.lt_succ_of_le (min_le_left _ _)⟩)

theorem coded (h : b ≤ d+u) (i : ℕ) : cell (code b u d) i = min d (part b u i) := by
  change min (min d u) (min (2*d) (shrink b u d) - i * min d u) = min d (min u (b-i*u))
  unfold shrink
  split_ifs with e
  · rw [min_eq_right e]
    omega
  · rw [min_eq_left (by omega : d ≤ u)]
    rcases i with _|_|i
    · simp; omega
    · simp; omega
    · have h₁ := Nat.mul_le_mul_right d (show 2 ≤ i+1+1 by omega)
      have h₂ := Nat.mul_le_mul_right u (show 2 ≤ i+1+1 by omega)
      omega

theorem cost_le (b u d k : ℕ) : mass k (code b u d) ≤ b := by
  unfold mass cell
  rw [sum_part]
  simp only [code,shrink]
  split_ifs <;> omega

theorem covered (h : b ≤ k*u) (le : b ≤ d+u) (j : ℕ) (hj : j < k) :
    min d (b-part b u j) ≤ others k (code b u d) j := by
  have e := rest_add (f:=part b u) hj
  rw [sum_part,min_eq_left h] at e
  rw [show b - part b u j = rest k (part b u) j by omega]
  exact cap_rest d k (fun i => (coded le i).ge) j

theorem legal {v z h l : ℕ} (hd : 0 < d) (hb : 0 < b)
    (x : a ≤ d+p) (y : b ≤ d+u) (z' : c ≤ d+w) (degree : d+u ≤ a+b+c)
    (left : Pivot k v a b h p u)
    (center : Pivot k a b c p u w)
    (right : Pivot k b c z u w l) :
    Legal k (code a p d) (code b u d) (code c w d) := by
  constructor
  · rw [coded y,part,zero_mul]
    have hu : 0 < u := by
      have := center.size
      by_contra! e
      rw [show u=0 by omega,mul_zero] at this
      omega
    omega
  intro i hi occ
  let j := k-1-i
  have hj : j < k := by unfold j; omega
  rw [coded y] at occ
  have hx := share (by unfold j;omega : i+1+j=k) left center right (by omega)
  have low := cap_add _ _ _ _
    (cap_add _ _ _ _ (covered left.size x j hj) (covered center.size y i hi))
    (covered right.size z' j hj)
  exact le_trans (by omega) low

end E612.Odd.Palette
