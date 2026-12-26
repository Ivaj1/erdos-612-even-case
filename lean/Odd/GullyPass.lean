import Odd.GullyCode

namespace E612.Odd.Cross.Strip.Slab.Gully
variable {s : Stream} {a b q i j k : ℕ}

def Pass (s : Stream) (a b q lo hi : ℕ) : Prop :=
  ∀ n, lo≤n → n<hi →
    let p := n/109+1
    let w := n%109+1
    (14≤q ∧ (q<p ∨ q<w)) ∨ needed a b p q w ≠ true ∨ needed a b w q p ≠ true ∨
      check s a b p q w = true

theorem certify (h : runs s a b q i j = true) : Pass s a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show n-i+i=n by omega,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
  dsimp only
  grind

theorem append (h : Pass s a b q i j) (t : Pass s a b q j k) : Pass s a b q i k := by
  intro n l r
  by_cases b : n < j
  · exact h n l b
  exact t n (by omega) r
end E612.Odd.Cross.Strip.Slab.Gully
