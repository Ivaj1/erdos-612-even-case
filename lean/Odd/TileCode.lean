import Odd.GullyLoad
import Odd.GullyPass

/-! Small-rate screening before constructing packed translated row windows.
The 36 by 36 square is justified separately, independently of any price. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option maxHeartbeats 2000000
def cost (p q w : ℕ) :=
  let n := min (q-p) (q-w)
  51*((p-q)+(w-q)) + 12*((q-p-n)+(q-w-n)) + 8*n

def free (a p q w : ℕ) := a*cost p q w + 100*(27*a+fee q) ≤ 100*a*(p+q+w)
instance (a p q w : ℕ) : Decidable (free a p q w) := by unfold free; infer_instance

def batch (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/36+1
    let w := n%36+1
    decide (14≤q ∧ (q<p ∨ q<w)) || decide (free a p q w) ||
      !needed a b p q w || !needed a b w q p || check s a b p q w

def Slice (s : Stream) (a b q lo hi : ℕ) : Prop :=
  ∀ n, lo≤n → n<hi →
    let p := n/36+1
    let w := n%36+1
    (14≤q ∧ (q<p ∨ q<w)) ∨ free a p q w ∨ needed a b p q w ≠ true ∨
      needed a b w q p ≠ true ∨ check s a b p q w = true

variable {s : Stream} {a b q i j k : ℕ}
theorem certifySlice (h : batch s a b q i j = true) : Slice s a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show n-i+i=n by omega,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
  dsimp only
  grind

theorem link (h : Slice s a b q i j) (t : Slice s a b q j k) : Slice s a b q i k := by
  intro n l r
  by_cases b : n < j
  · exact h n l b
  exact t n (by omega) r

def Full (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 36 → Slice s a b q 0 1296
end E612.Odd.Cross.Strip.Slab.Gully.Tile
