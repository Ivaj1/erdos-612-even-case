import Odd.FrostBoard

/-! The t=8 checker. The row interval is a conservative cover of all
live transitions. Its completeness is proved separately in FrostRange. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
open E612.WideWords
set_option maxHeartbeats 6000000

def plus8 (a b q : ℕ) := 2*(if q≤12 then a else b)*q+8
def minus8 (a b q : ℕ) := 24*(if q≤12 then a else b)+q
def den8 (a b x z q : ℕ) := plus8 a b q + x + z - minus8 a b q
def fee8 (q : ℕ) := q-8
def free8 (a p q w : ℕ) := a*Tile.cost p q w + 100*(24*a+fee8 q) ≤ 100*a*(p+q+w)
instance (a p q w : ℕ) : Decidable (free8 a p q w) := by unfold free8; infer_instance

def roof (b p q w : ℕ) := 12*b+q-(5+max p w)
def highD (a b p q w : ℕ) :=
  let A := plus8 a b q
  let B := minus8 a b q
  let m := p+w
  let h := A+roof b p q w-B
  if m<q then min h (q*(A-B)/(q-m)) else h
def allowed (a b p q w : ℕ) :=
  12<q ∨ (25≤p+q+w ∧ q*roof b p q w ≤ (p+w)*(plus8 a b q+roof b p q w-minus8 a b q))
instance (a b p q w : ℕ) : Decidable (allowed a b p q w) := by unfold allowed;infer_instance
def first8 (a b p q w : ℕ) :=
  max (max 1 (q+1-p)) (minus8 a b q - (plus8 a b q + (p-q)*highD a b p q w/q))
def last8 (a b p q w : ℕ) := min (width b-1) (highD a b p q w*w/q)

def stripe8 (s : Stream) (a b p q w lo len : ℕ) : Bool :=
  let n := len*width b
  let A := axes b
  let i := A.X n
  let j := A.Y n
  let l := s.read b 0 (lo+p-q)
  let r := s.read b (width b+w-q) (lo-1)
  let den := i+j+onesAt n (plus8 a b q+lo)
  let k := minus8 a b q
  blank n (l &&& r &&&
    ge n (den*p) (i*q+onesAt n (k*p)) &&&
    ge n (den*w) (j*q+onesAt n (k*w+lo*q)) &&&
    ge n (cut n 1048575 r+onesAt n (a*24+fee8 q))
      (cut n 1048575 l+onesAt n (a*(p+q+w)+1)))

def check8 (s : Stream) (a b p q w : ℕ) :=
  let lo := first8 a b p q w
  let h := last8 a b p q w+1-lo
  (List.range ((h+119)/120)).all fun k =>
    stripe8 s a b p q w (lo+k*120) (min 120 (h-k*120))

def batch8 (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/30+1
    let w := n%30+1
    decide (free8 a p q w) || decide (¬ allowed a b p q w) || check8 s a b p q w

def Slice8 (s : Stream) (a b q lo hi : ℕ) : Prop :=
  ∀ n, lo≤n → n<hi →
    let p := n/30+1
    let w := n%30+1
    free8 a p q w ∨ ¬allowed a b p q w ∨ check8 s a b p q w = true

variable {s : Stream} {a b q i j k : ℕ}
theorem certify8 (h : batch8 s a b q i j = true) : Slice8 s a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show n-i+i=n by omega,Bool.or_eq_true,decide_eq_true_eq] at e
  exact or_assoc.mp e

theorem link8 (h : Slice8 s a b q i j) (t : Slice8 s a b q j k) : Slice8 s a b q i k := by
  intro n l r
  by_cases b : n < j
  · exact h n l b
  exact t n (by omega) r

def Full8 (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 6 ≤ q → q ≤ 24 → Slice8 s a b q 0 900

end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost
