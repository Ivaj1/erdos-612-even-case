import Odd.PaletteTest

/-! Compress the influence of a previous layer. Only the contribution
opposite the last occupied class and a bounded increment are needed. -/
namespace E612.Odd.Loads
open Palette
variable {k r d t : ℕ} {A B C : Letter d}

def first (k : ℕ) (B : Letter d) := last k B - 1
def finalSlot (k : ℕ) (B : Letter d) :=
  let m := last k B
  if m < k ∧ 0 < cell B m then m else m-1

theorem order (k : ℕ) (B : Letter d) :
    first k B ≤ finalSlot k B ∧ finalSlot k B ≤ last k B := by
  unfold first finalSlot
  dsimp only
  split <;> omega

theorem tests (hk : 0 < k) (b : 0 < cell B 0) :
    Legal k A B C ↔
      d ≤ free k A (k-1-first k B) + free k B (first k B) + free k C (k-1-first k B) ∧
      d ≤ free k A (k-1-finalSlot k B) + free k B (finalSlot k B) + free k C (k-1-finalSlot k B) := by
  have hi : first k B < k := by
    have h : last k B ≤ k := min_le_left _ _
    unfold first
    omega
  have occ : 0 < cell B (first k B) := by
    by_cases h : last k B = 0
    · simpa [first,h] using b
    rw [full (k:=k) (by unfold first;omega)]
    exact lt_of_lt_of_le b (min_le_left _ _)
  rw [← check_iff,check]
  unfold test finalSlot
  dsimp only
  change (0 < cell B 0 ∧ (first k B < k → 0 < cell B (first k B) → _) ∧ _) ↔ _
  split
  · grind [first]
  · grind [first]

def base (k : ℕ) (B A : Letter d) := free k A (k-1-finalSlot k B)
def extra (k : ℕ) (B A : Letter d) := free k A (k-1-first k B) - base k B A
def allowance (k : ℕ) (B : Letter d) := free k B (finalSlot k B) - free k B (first k B)
def bump (k : ℕ) (B A : Letter d) := min (allowance k B) (extra k B A)

theorem split_left (k : ℕ) (B A : Letter d) :
    base k B A + extra k B A = free k A (k-1-first k B) := by
  have := (order k B).1
  exact Nat.add_sub_of_le (free_up A (by omega))

theorem split_middle (k : ℕ) (B : Letter d) :
    free k B (first k B) + allowance k B = free k B (finalSlot k B) :=
  Nat.add_sub_of_le (free_up B (order _ _).1)

def enough (k : ℕ) (B : Letter d) (x y z w : ℕ) :=
  0 < cell B 0 ∧ d ≤ x + free k B (first k B) + z + min (allowance k B) (y+w)
instance (B : Letter d) (x y z w : ℕ) : Decidable (enough k B x y z w) := by
  unfold enough; infer_instance

theorem enough_iff (hk : 0 < k) :
    enough k B (min d (base k B A)) (bump k B A) (min d (base k B C)) (bump k B C)
      ↔ Legal k A B C := by
  by_cases occ : 0 < cell B 0
  · rw [tests hk occ,← split_left k B A,← split_left k B C,← split_middle k B]
    unfold enough bump
    unfold base
    omega
  exact iff_of_false (fun h => occ h.1) (fun h => occ h.1)

theorem free_drop (B : Letter d) (i j : ℕ) :
    free k B i - free k B j ≤ cell B j := by unfold free; omega

theorem small_cap (hr : 0 < r) (hd : d ≤ 3*r*t) (h : r ≤ last (2*r) B) :
    B.2.val ≤ 6*t := by
  have e : r*B.2.val ≤ B.1.val :=
    (Nat.mul_le_mul_right _ (le_trans h (min_le_right _ _))).trans (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_left _ hr
  have f : B.1.val ≤ 2*d := Nat.le_of_lt_succ B.1.isLt
  nlinarith only [e,f,hd]

theorem small_cell (hr : 0 < r) (hd : d ≤ 3*r*t) {j : ℕ} (h : r ≤ j) :
    cell B j ≤ 6*t := by
  by_cases z : 0 < cell B j
  · have e : j*B.2.val < B.1.val := by unfold cell part at z; omega
    have u : 0 < B.2.val := lt_of_lt_of_le z (min_le_left _ _)
    have le : j ≤ B.1.val / B.2.val := (Nat.le_div_iff_mul_le u).mpr e.le
    exact (min_le_left _ _).trans (small_cap hr hd (le_min (by omega) (h.trans le)))
  · omega

theorem bump_le (hr : 0 < r) (hd : d ≤ 3*r*t) (A B : Letter d) :
    bump (2*r) B A ≤ 6*t := by
  by_cases hi : r ≤ last (2*r) B
  · exact (min_le_left _ _).trans ((free_drop B _ _).trans
      ((min_le_left _ _).trans (small_cap hr hd hi)))
  have := (order (2*r) B).2
  exact (min_le_right _ _).trans ((free_drop A _ _).trans (small_cell hr hd (by omega)))

end E612.Odd.Loads
