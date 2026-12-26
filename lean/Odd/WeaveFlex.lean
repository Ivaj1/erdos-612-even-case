import Odd.WeaveSegment

/-! The same verification split for two kinds of prices. The original
instances are related to this form by the lemmas in WeaveFixed. -/
namespace E612.Odd.Weave.Rated
open E612.Words Adaptive
open Joint (Spec)
open Prism (col)

structure Rates where
  s : Spec
  credit : Book
  fee : Book
  radius : Nat

def credits (a : Rates) := col a.credit
def inside (a : Rates) (d : Data) (j x : Nat) :=
  Joint.within a.s (lab x) &&
  Nat.beq (active a.s j &&& ge 35
    (src x + credits a + extra d x + neg a.s*rise x)
    (lab x + pos a.s*rise x + ones 35)) 0

def unitCheck (a : Rates) (d : Data) (i j k s h : Nat) :=
  let x := datum d i j s h
  let y := datum d j k s h
  same d j k s h && source a.s i j (h*s) x y && inside a d j y
def turn (a : Rates) (d : Data) (i j k s h : Nat) :=
  unitCheck a d i j k s h && unitCheck a d j k i s h && unitCheck a d k i j s h
def leaf (a : Rates) (P : Book) (d : Data) (i j k s h : Nat) :=
  let x := rise (datum d i j s h)
  let y := rise (datum d j k s h)
  let z := rise (datum d k i s h)
  Nat.beq (x+y+z) 196608 && flat P i j k s h x y &&
  Nat.beq (rise (datum d i k s h)) x &&
  Nat.beq (rise (datum d j i s h)) y &&
  Nat.beq (rise (datum d k j s h)) z &&
  turn a d i j k s h && turn a d i k j s h
def node (g : Rates) (P : Book) (D : Data) (bits : Nat) :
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
def root (g : Rates) (P : Book) (D : Data) (i l : Nat) :=
  let j := i+l/2
  let s := l%2
  node g P D (D.hints i >>> (88*l)) 4 (16*i) (16*j) (16*(177-i-j-s)) s 16 0
def batch (g : Rates) (P : Book) (D : Data) (i l n : Nat) :=
  loop (fun z => root g P D i (l+z)) n
def fee (a : Rates) := a.fee
def radius (a : Rates) := a.radius
def tolls (a : Rates) := col (fee a)
def gain (a : Rates) (w v : Nat) := (radius a/a.s.distance w-1)*v
def delta (a : Rates) (d : Data) (x y z : Nat) : Nat :=
  if key x = 0 then 0 else if key y = 0 then 0 else if key z = 0 then 0 else
  col (fun w => gain a w (min (dig (extra d x) (w-1))
    (min (dig (extra d y) (w-1)) (dig (extra d z) (w-1)))))
def compareAt (a : Rates) (j : Nat) (up : Bool) (x y v : Nat) :=
  let p := src x + credits a
  let q := lab y + tolls a + v + ones 35
  let test := fun r => Nat.beq (mask a.s j up &&&
    ge 35 (p + neg a.s*r) (q + pos a.s*r)) 0
  test (rise x) && test (rise y)
def bridge (a : Rates) (d : Data) (j x y z : Nat) :=
  let v := delta a d x y z
  compareAt a j true x z v && compareAt a j false z x v

def line (a : Rates) (d : Data) (j i : Nat) :=
  let b := start d j i
  let e := start d j (i+1)
  let l := e-1
  let id := owner d j l
  let x := code d id
  let y := cell d j e
  Nat.ble (b+1) e && Nat.ble e (stop j) &&
  (if b=l then true else repeated (d.rows j) b (e-b) id) &&
  (if e = stop j then true else
    bridge a d j x x y &&
    (if e+1 = stop j then true else
     if owner d j e = owner d j (e+1) then true
     else bridge a d j x y (cell d j (e+1))))
def chunk (a : Rates) (d : Data) (j lo n : Nat) :=
  loop (fun i => line a d j (lo+i)) n
def row (a : Rates) (d : Data) (j : Nat) :=
  header d j && chunk a d j 0 (count d j)
def block (a : Rates) (d : Data) (j n : Nat) :=
  loop (fun i => row a d (j+i)) n

variable {g : Rates} {P : Book} {d : Data} {i a b c : Nat}
def Chart (g : Rates) (P : Book) (d : Data) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → Slice (root g P d i) 0 (178-3*i)

theorem Chart.join (h : Chart g P d a b) (k : Chart g P d b c) : Chart g P d a c := by
  intro i lo hi
  by_cases hi' : i < b
  · exact h _ lo hi'
  exact k _ (by omega) hi

theorem Chart.single (h : Slice (root g P d i) 0 (178-3*i)) : Chart g P d i (i+1) := by
  intro j lo hi
  rwa [show j=i by omega]

theorem geometry (g : Rates) (P : Book) (d : Data) (i a n : Nat)
    (ok : batch g P d i a n = true) : Slice (root g P d i) a (a+n) :=
  atPart _ _ _ ok

theorem horizontal (g : Rates) (d : Data) (a n : Nat)
    (ok : block g d a n = true) : Slice (row g d) a (a+n) :=
  atPart _ _ _ ok
end E612.Odd.Weave.Rated
