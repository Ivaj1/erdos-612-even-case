import Odd.WeaveLoad
import Odd.PrismCore

/-!
A cell index is shared by geometry, local transfers and horizontal comparisons.
The three stored fields are the label, a majorant of the admitted source labels,
and the slope plus a pointer into a sparse reserve array.
-/
namespace E612.Odd.Weave
open E612.Words Adaptive
open Joint (Spec)
open Prism (col)
def code (d : Data) (i : Nat) : Nat :=
  (d.entries (i/64) >>> (1712*(i%64))) % (1 <<< 1712)
def owner (d : Data) (j l : Nat) := dig (d.rows j) l
def cell (d : Data) (j l : Nat) := code d (owner d j l)
def src (x : Nat) := lab (x >>> 840)
def rise (x : Nat) := (x >>> 1680) % 131072
def key (x : Nat) := x >>> 1697
def extra (d : Data) (x : Nat) :=
  if key x = 0 then 0 else cut 35 4095 (d.reserves (key x))
def pos (a : Spec) := col (fun w => w-a.t)
def neg (a : Spec) := col (fun w => a.t-w)
def credits (a : Spec) := col a.credit
def active (a : Spec) (j : Nat) :=
  (ones 35*H) &&& ge 35 (col (fun w => min 262143 (Joint.single a w))) (ones 35*j)
def source (a : Spec) (i j b x y : Nat) :=
  Nat.beq (Bn*H &&& Joint.valid a i j b &&&
    ge 1296 (head (lab x)) (tail (src y)+Bn)) 0
def inside (a : Spec) (d : Data) (j x : Nat) :=
  Joint.within a (lab x) &&
  Nat.beq (active a j &&& ge 35
    (src x + credits a + extra d x + neg a*rise x)
    (lab x + pos a*rise x + ones 35)) 0

/-- A whole row segment of a dyadic triangle shares an index. -/
def first (k s h b : Nat) := if s=0 then 2*k else 2*k+2*(h-b)-1
def width (s h b : Nat) := if s=0 then 2*(h-b)-1 else 2*b+1
def repeated (x l n v : Nat) :=
  Nat.beq ((x >>> (24*l)) &&& ((1 <<< (24*n))-1)) (ones n*v)
def tag (d : Data) (j k s h : Nat) :=
  owner d (j+(h-1)*s) (2*k+s)
def same (d : Data) (j k s h : Nat) :=
  if h=1 then true else
    loop (fun b => repeated (d.rows (j+b)) (first k s h b) (width s h b) (tag d j k s h)) h
def datum (d : Data) (j k s h : Nat) := code d (tag d j k s h)
def unitCheck (a : Spec) (d : Data) (i j k s h : Nat) :=
  let x := datum d i j s h
  let y := datum d j k s h
  same d j k s h && source a i j (h*s) x y && inside a d j y
def turn (a : Spec) (d : Data) (i j k s h : Nat) :=
  unitCheck a d i j k s h && unitCheck a d j k i s h && unitCheck a d k i j s h
def leaf (a : Spec) (P : Book) (d : Data) (i j k s h : Nat) :=
  let x := rise (datum d i j s h)
  let y := rise (datum d j k s h)
  let z := rise (datum d k i s h)
  Nat.beq (x+y+z) 196608 && flat P i j k s h x y &&
  Nat.beq (rise (datum d i k s h)) x &&
  Nat.beq (rise (datum d j i s h)) y &&
  Nat.beq (rise (datum d k j s h)) z &&
  turn a d i j k s h && turn a d i k j s h
def node (g : Spec) (P : Book) (D : Data) (bits : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,i,j,k,s,_,_ => if i ≤ j ∧ j ≤ k then leaf g P D i j k s 1 else true
  | r+1,i,j,k,s,h,z =>
    if i ≤ j ∧ j ≤ k then
      if (bits >>> z)%2 = 0 ∧ i < j ∧ j < k then leaf g P D i j k s h
      else
        let d := h/2
        let a := (1-s)*d
        let b := s*d
        node g P D bits r (i+a) (j+b) (k+b) s d (4*z+1) &&
        node g P D bits r (i+b) (j+a) (k+b) s d (4*z+2) &&
        node g P D bits r (i+b) (j+b) (k+a) s d (4*z+3) &&
        node g P D bits r (i+b) (j+b) (k+b) (1-s) d (4*z+4)
    else true
def root (g : Spec) (P : Book) (D : Data) (i l : Nat) :=
  let j := i+l/2
  let s := l%2
  node g P D (D.hints i >>> (88*l)) 4 (16*i) (16*j) (16*(177-i-j-s)) s 16 0
def batch (g : Spec) (P : Book) (D : Data) (i l n : Nat) :=
  loop (fun z => root g P D i (l+z)) n
end E612.Odd.Weave
