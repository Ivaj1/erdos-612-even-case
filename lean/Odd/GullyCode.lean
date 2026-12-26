import Odd.SlabChunk
/-! A reverse-difference stream. The specification uses only the decoded
function. Any numeric tree is sound if the subsequent checks succeed. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open E612.Words
set_option maxRecDepth 16384

def unroll (n v : ℕ) (wide : Bool) :=
  if wide then
    let m := (n+1)/2
    cut m 4095 v + (cut m 4095 (v >>> 12) <<< (24*m))
  else
    let m := (n+2)/3
    cut m 255 v + ((cut m 255 (v >>> 8) + (cut m 255 (v >>> 16) <<< (24*m))) <<< (24*m))

def unpack (a n v : ℕ) :=
  let c := unroll n v (decide (255<85*a/100+43*a/100))
  let t := 85*a/100
  ((c <<< 24) / (B-1)) + ones n*(H-n*t) + stairs n*t


def rows := 256
def span (b : ℕ) := width b*rows

structure Stream where
  piece : ℕ → ℕ

def Stream.page (s : Stream) (b k : ℕ) := s.piece k % (1 <<< (24*span b))

def Stream.read (s : Stream) (b x z : ℕ) :=
  let n := span b
  let k := z/rows
  let j := x+width b*(z%rows)
  ((s.page b k + (s.page b (k+1) <<< (24*n))) >>> (24*j))

def twice (w v : ℕ) := v+(v <<< (24*w))

def axes (b : ℕ) : Board :=
  let w := width b
  let x := twice w (stairs w)
  let x := twice (2*w) x
  let x := twice (4*w) x
  let x := twice (8*w) x
  let x := twice (16*w) x
  let x := twice (32*w) x
  let x := twice (64*w) x
  let x := twice (128*w) x
  ⟨x,(stairs (span b)-x)/w,0⟩

/-- The two cuts have a common displacement on an entire interval of rows. -/
def stripe (s : Stream) (a b p q w lo len : ℕ) : Bool :=
  let n := len*width b
  let A := axes b
  let i := A.X n
  let j := A.Y n
  let l := s.read b 0 (lo+p-q)
  let r := s.read b (width b+w-q) (lo-1)
  let den := i+j+onesAt n (plus a b q+lo)
  let k := minus a b q
  blank n (l &&& r &&&
    ge n (den*p) (i*q+onesAt n (k*p)) &&&
    ge n (den*w) (j*q+onesAt n (k*w+lo*q)) &&&
    ge n (cut n 262143 r+onesAt n (a*27+fee q))
      (cut n 262143 l+onesAt n (a*(p+q+w)+1)))

def collar (p q : ℕ) := 14≤q ∧ 1<p
instance (p q : ℕ) : Decidable (collar p q) := by unfold collar;infer_instance

def start (a b p q w : ℕ) : ℕ :=
  let lo := first a b p q w
  if collar p q then
    if p+w<q+2 then
      max (max lo (q+2-p)) ((w-1)*(plus a b q-minus a b q)/(q+2-(p+w)))
    else width b
  else if q≤13 ∧ floorSum q<p+w ∧ p≤q then
    max lo ((q-p)*firstD a b p q w/q+minus a b q-plus a b q)
  else lo

def stop (a b p q w : ℕ) : ℕ :=
  let hi := last a b p q w
  if q≤13 ∧ floorSum q<p+w ∧ q+1≤p then
    min hi (minus a b q-(plus a b q+(p-(q+1))*firstD a b p q w/q))
  else hi

def check (s : Stream) (a b p q w : ℕ) :=
  let lo := start a b p q w
  let h := stop a b p q w+1-lo
  (if collar p q ∧ p≤q then stripe s a b p q w (q+1-p) 1 else true) &&
  (List.range ((h+239)/240)).all fun k =>
    stripe s a b p q w (lo+k*240) (min 240 (h-k*240))

def runs (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/109+1
    let w := n%109+1
    decide (14≤q ∧ (q<p ∨ q<w)) ||
      !needed a b p q w || !needed a b w q p || check s a b p q w

end E612.Odd.Cross.Strip.Slab.Gully
