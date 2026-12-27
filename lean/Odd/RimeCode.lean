import Odd.RimeBoard

/-! The t=9 checker. The row interval is a conservative cover of all
live transitions. Its completeness is proved separately in RimeRange. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
open E612.WideWords
set_option maxHeartbeats 6000000

def roof (b p q w : ℕ) := 14*b+q-(10+max p w)
def highD (a b p q w : ℕ) :=
  let A := plus a b q
  let B := minus a b q
  let m := p+w
  let h := A+roof b p q w-B
  if m<q then min h (q*(A-B)/(q-m)) else h
def allowed (a b p q w : ℕ) :=
  13<q ∨ (28≤p+q+w ∧ q*roof b p q w ≤ (p+w)*(plus a b q+roof b p q w-minus a b q))
instance (a b p q w : ℕ) : Decidable (allowed a b p q w) := by unfold allowed;infer_instance
def first9 (a b p q w : ℕ) :=
  max (max 1 (q+1-p)) (minus a b q - (plus a b q + (p-q)*highD a b p q w/q))
def last9 (a b p q w : ℕ) := min (width b-1) (highD a b p q w*w/q)

def check9 (s : Stream) (a b p q w : ℕ) :=
  let lo := first9 a b p q w
  let h := last9 a b p q w+1-lo
  (List.range ((h+119)/120)).all fun k =>
    stripe s a b p q w (lo+k*120) (min 120 (h-k*120))

def batch9 (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/36+1
    let w := n%36+1
    decide (free a p q w) || decide (¬ allowed a b p q w) || check9 s a b p q w

def Slice9 (s : Stream) (a b q lo hi : ℕ) : Prop :=
  ∀ n, lo≤n → n<hi →
    let p := n/36+1
    let w := n%36+1
    free a p q w ∨ ¬allowed a b p q w ∨ check9 s a b p q w = true

variable {s : Stream} {a b q i j k : ℕ}
theorem certify9 (h : batch9 s a b q i j = true) : Slice9 s a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show n-i+i=n by omega,Bool.or_eq_true,decide_eq_true_eq] at e
  exact or_assoc.mp e

theorem link9 (h : Slice9 s a b q i j) (t : Slice9 s a b q j k) : Slice9 s a b q i k := by
  intro n l r
  by_cases b : n < j
  · exact h n l b
  exact t n (by omega) r

def Full9 (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 28 → Slice9 s a b q 0 1296

end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North
