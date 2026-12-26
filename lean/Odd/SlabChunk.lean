import Odd.SlabCheck
/-! Splitting the triple enumeration affects resource use only. -/
namespace E612.Odd.Cross.Strip.Slab
variable {T : Board} {a b q i j k : ℕ}

def test (T : Board) (a b q i j : ℕ) : Bool :=
  (List.range (j-i)).all fun offset =>
    let n := i+offset
    let p := n/109+1
    let w := n%109+1
    (decide (14≤q ∧ (q<p ∨ q<w))) || entry T a b p q w

def Pass (T : Board) (a b q i j : ℕ) : Prop :=
  ∀ n, i ≤ n → n < j →
    (14≤q ∧ (q<n/109+1 ∨ q<n%109+1)) ∨ entry T a b (n/109+1) q (n%109+1) = true

theorem certify (h : test T a b q i j = true) : Pass T a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show i+(n-i)=n by omega,Bool.or_eq_true,decide_eq_true_eq] at e
  exact e

theorem append (h : Pass T a b q i j) (t : Pass T a b q j k) : Pass T a b q i k := by
  intro n l r
  by_cases b : n<j
  · exact h n l b
  exact t n (by omega) r
end E612.Odd.Cross.Strip.Slab
