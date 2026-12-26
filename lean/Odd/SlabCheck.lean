import Odd.BeamPack
import Layer.Words

/-! All cuts use the same square array. Each individual comparison
covers a row interval for one triple (p,q,w), with two linear guards. -/
namespace E612.Odd.Cross.Strip.Slab
open E612.Words
set_option maxHeartbeats 4000000

structure Board where
  xs : ℕ
  ys : ℕ
  values : ℕ

def width (b : ℕ) := 14*b
def area (b : ℕ) := width b * width b
def shift (y k : ℕ) := y >>> (24*k)
def onesAt (n k : ℕ) := ones n * k
def blank (n mask : ℕ) : Bool := ones n*H &&& mask == 0
def fee (q : ℕ) := q-9

namespace Board
variable (T : Board)

def X (n : ℕ) := cut n 4095 T.xs
def Y (n : ℕ) := cut n 4095 T.ys
def V (n j : ℕ) := cut n 262143 (shift T.values j)
def val (b x z : ℕ) := dig (T.V (area b) 0) (x+width b*z)
def rate (a b x z : ℕ) : ℚ :=
  if x<width b ∧ z<width b then ((T.val b x z:ℚ)-131072)/a else 0

def axes (b : ℕ) : Bool :=
  let n := area b
  T.X n + T.Y n * width b == stairs n &&
    blank n (ge n (T.X n) (onesAt n (width b)))

def valid (b : ℕ) : Bool :=
  let n := area b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (14*b-10)) (x+y) &&&
    ge n (onesAt n (27*b-10)) (x*2+y) &&&
    ge n (onesAt n (27*b-10)) (x+y*2)
  blank n (m &&& (T.values ^^^ (ones n*H)))

def limit (n a V bound co : ℕ) : Bool :=
  blank n (ge n V (onesAt n 131073) &&&
    ge n (V*16+co*a) (onesAt n (16*131072+bound*a+1))) &&
  blank n (ge n (onesAt n 131071) V &&&
    ge n (onesAt n (16*131072)+co*a) (V*16+onesAt n (bound*a+1)))

def walls (a b : ℕ) : Bool :=
  let n := area b
  let x := T.X n
  let y := T.Y n
  let v := T.V n 0
  limit n a v (28*a-52) ((x+y)*2) &&
  limit n a v (27*a-43) (x*2+y) &&
  limit n a v (27*a-43) (x+y*2)

def grad (a b : ℕ) : Bool :=
  let n := area b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (width b-2)) x &&& ge n (onesAt n (width b-2)) y
  let v := T.V n 0
  let r := T.V n 1
  let u := T.V n (width b)
  blank n (m &&& ge n r (v+onesAt n (85*a/100+1))) &&
  blank n (m &&& ge n v (r+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n v (u+onesAt n (85*a/100+1))) &&
  blank n (m &&& ge n u (v+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n u (r+onesAt n (23*a/100+1)))

def band (a b p q w lo hi : ℕ) : Bool :=
  let n := (hi+1-lo)*width b
  let x := T.X n
  let y := T.Y n
  let k := if q≤13 then a else b
  let left := x+y+onesAt n (2*k*q+9+lo)
  let right := 27*k+q
  let l := width b*(lo+p-q)
  let r := width b*lo+w-q
  let s := shift T.values l
  let t := shift T.values r
  blank n (s &&& t &&&
    ge n (left*p) (x*q+onesAt n (right*p)) &&&
    ge n (left*w) (y*q+onesAt n (right*w+lo*q)) &&&
    ge n (cut n 262143 t + onesAt n (a*27+fee q))
      (cut n 262143 s + onesAt n (a*(p+q+w)+1)))

end Board

def plus (a b q : ℕ) := 2*(if q≤13 then a else b)*q+9
def minus (a b q : ℕ) := 27*(if q≤13 then a else b)+q
def ceiling (b p q w : ℕ) := 14*b+q-10-max p w
def firstD (a b p q w : ℕ) := q*(minus a b q-plus a b q)/(p+w-q)
def lastD (a b p q w : ℕ) :=
  let h := plus a b q+ceiling b p q w-minus a b q
  let v := if p+w<q then min h (q*(plus a b q-minus a b q)/(q-(p+w))) else h
  if q≤13 ∧ floorSum q<p+w ∧ q+2<p+w then
    min v (q*(minus a b q-plus a b q)/(p+w-(q+2)))
  else v
def first (a b p q w : ℕ) :=
  max (max 1 (q+1-p)) (max
    (minus a b q-(plus a b q+(p-q)*lastD a b p q w/q))
    (if q≤13 ∧ floorSum q<p+w then (w-1)*firstD a b p q w/q else 0))
def last (a b p q w : ℕ) :=
  let h := min (width b-1) (w*lastD a b p q w/q)
  if floorSum q<p+w then min h
    (max (q+1-p) (minus a b q+(q+1-p)*lastD a b p q w/q-plus a b q))
  else h

def cheap (a p q w : ℕ) :=
  a*cap p q w + 100*(a*27 + fee q) ≤ 100*a*(p+q+w)
instance (a p q w : ℕ) : Decidable (cheap a p q w) := by unfold cheap;infer_instance

def needed (a b p q w : ℕ) : Bool :=
  decide (floorSum q≤p+w) && !decide (cheap a p q w) &&
    decide (firstD a b p q w ≤ lastD a b p q w) &&
    decide (first a b p q w ≤ last a b p q w)

def entry (T : Board) (a b p q w : ℕ) :=
  !needed a b p q w ||
    T.band a b p q w (first a b p q w) (last a b p q w)

def rows (T : Board) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi+1-lo)).all fun i =>
    (List.range 109).all fun j => entry T a b (i+lo) q (j+1)

end E612.Odd.Cross.Strip.Slab
