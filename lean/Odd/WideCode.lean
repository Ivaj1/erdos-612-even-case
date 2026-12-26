import Odd.WideWords
import Odd.TileCode

/-! A 128-row page and two translated windows. Width fits a 13-bit coordinate.
The bound is shared by every remaining block. The arithmetic proofs in
WideGeometry and WideSound handle all lanes, including nonselected ones. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
open E612.WideWords
set_option maxHeartbeats 6000000

structure Board where
  xs : ℕ
  ys : ℕ
  values : ℕ
def shift (y k : ℕ) := y >>> (27*k)
def onesAt (n k : ℕ) := ones n * k
def blank (n mask : ℕ) : Bool := ones n*H &&& mask == 0
namespace Board
variable (T : Board)

def X (n : ℕ) := cut n 8191 T.xs
def Y (n : ℕ) := cut n 8191 T.ys
def V (n j : ℕ) := cut n 1048575 (shift T.values j)
def limit (n a V bound co : ℕ) : Bool :=
  blank n (ge n V (onesAt n 524289) &&&
    ge n (V*16+co*a) (onesAt n (16*524288+bound*a+1))) &&
  blank n (ge n (onesAt n 524287) V &&&
    ge n (onesAt n (16*524288)+co*a) (V*16+onesAt n (bound*a+1)))
end Board

def unroll (n v : ℕ) (wide : Bool) :=
  if wide then
    let m := (n+1)/2
    cut m 4095 v + (cut m 4095 (v >>> 12) <<< (27*m))
  else
    let m := (n+2)/3
    cut m 255 v + ((cut m 255 (v >>> 8) + (cut m 255 (v >>> 16) <<< (27*m))) <<< (27*m))

def unpack (a n v : ℕ) :=
  let c := unroll n v (decide (255<85*a/100+43*a/100))
  let t := 85*a/100
  ((c <<< 27) / (B-1)) + ones n*(H-n*t) + stairs n*t


def rows := 128
def span (b : ℕ) := width b*rows

structure Stream where
  piece : ℕ → ℕ

def Stream.page (s : Stream) (b k : ℕ) := s.piece k % (1 <<< (27*span b))

def Stream.read (s : Stream) (b x z : ℕ) :=
  let n := span b
  let k := z/rows
  let j := x+width b*(z%rows)
  ((s.page b k + (s.page b (k+1) <<< (27*n))) >>> (27*j))

def twice (w v : ℕ) := v+(v <<< (27*w))

def axes (b : ℕ) : Board :=
  let w := width b
  let x := twice w (stairs w)
  let x := twice (2*w) x
  let x := twice (4*w) x
  let x := twice (8*w) x
  let x := twice (16*w) x
  let x := twice (32*w) x
  let x := twice (64*w) x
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
    ge n (cut n 1048575 r+onesAt n (a*27+fee q))
      (cut n 1048575 l+onesAt n (a*(p+q+w)+1)))
def check (s : Stream) (a b p q w : ℕ) :=
  let lo := start a b p q w
  let h := stop a b p q w+1-lo
  (if collar p q ∧ p≤q then stripe s a b p q w (q+1-p) 1 else true) &&
  (List.range ((h+119)/120)).all fun k =>
    stripe s a b p q w (lo+k*120) (min 120 (h-k*120))

def runs (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/109+1
    let w := n%109+1
    decide (14≤q ∧ (q<p ∨ q<w)) ||
      !needed a b p q w || !needed a b w q p || check s a b p q w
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

end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide

/-! Emit a balanced term of compressed reverse differences. The graph
theorem never assumes the correctness of the extractor or of the search. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
open Lean Elab
def choose (xs : List Nat) (i : Nat) := xs.getD i 0

def glue (l r shift : Nat) := l+(r <<< (27*shift))
def fill (n v : Nat) := onesAt n 524288 + (v <<< 27)

private def assemble (lines : Array Expr) (width lo hi : Nat) : Expr :=
  if hi ≤ lo+1 then lines[lo]! else
    let mid := (hi+lo)/2
    mkApp3 (mkConst ``glue) (assemble lines width lo mid)
      (assemble lines width mid hi) (mkRawNatLit (width*(mid-lo)))
termination_by hi-lo
decreasing_by all_goals omega

private def digits (f : Nat → Nat) (s n : Nat) : Nat :=
  if n ≤ 32 then Id.run do
    let mut a := 0
    for j in [:n] do a := (a <<< 27) + f (s+(n-1-j))
    return a
  else
    let m := n/2
    digits f s m + (digits f (s+m) (n-m) <<< (27*m))
termination_by n
decreasing_by all_goals omega

elab "wideInput% " a:num b:num path:str : term => do
  let data ← IO.FS.readBinFile path.getString
  let wide := 255<85*a.getNat/100+43*a.getNat/100
  let mut pos := 0
  let line := fun i p => mkRawNatLit (unpack a.getNat i p)
  let mut lines := #[line 0 0]
  for _ in [1:14*b.getNat] do
    let n := data[pos]!.toNat + 256*data[pos+1]!.toNat
    let start := pos+2
    let m := if wide then (n+1)/2 else (n+2)/3
    let coeff := fun i =>
      if n ≤ i then 0 else
      if wide then
        data[start+2*(n-1-i)]!.toNat + 256*data[start+2*(n-1-i)+1]!.toNat
      else data[start+n-1-i]!.toNat
    let payload := digits (fun i => if wide then coeff i+4096*coeff (i+m)
       else coeff i+256*coeff (i+m)+65536*coeff (i+m+m)) 0 m
    lines := lines.push (line n payload)
    pos := start+n*(if wide then 2 else 1)
  unless data.size = pos do throwError "Unexpected length of the row stream"
  let w := 14*b.getNat
  let mut pages := #[]
  for i in [:(w+rows-1)/rows] do
    let v := assemble lines w (i*rows) (min w ((i+1)*rows))
    pages := pages.push (mkApp2 (mkConst ``fill) (mkRawNatLit (w*rows)) v)
  let ty := mkConst ``Nat
  let ls := pages.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l)
    (mkApp (mkConst ``List.nil [.zero]) ty)
  return mkApp (mkConst ``Stream.mk) (mkApp (mkConst ``choose) ls)
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
