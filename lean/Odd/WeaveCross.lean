import Odd.WeaveCore
/-! Check a boundary between two constant runs, and the extra interaction
if the next run has length one. Both directions are required. -/
namespace E612.Odd.Weave
open E612.Words Adaptive
open Joint (Spec)
open Prism (col)

def radius (a : Spec) := if a.t = 9 then 340 else 46
def bias (a : Spec) := if a.t = 9 then 22 else 235
def fee (a : Spec) (w : Nat) :=
  3*radius a*(a.credit w + bias a*(w-a.t) - bias a*(a.t-w))/(2*a.distance w)-69
def tolls (a : Spec) := col (fee a)
def gain (a : Spec) (w v : Nat) := (radius a/a.distance w-1)*v
def delta (a : Spec) (d : Data) (x y z : Nat) : Nat :=
  if key x = 0 then 0 else if key y = 0 then 0 else if key z = 0 then 0 else
  col (fun w => gain a w (min (dig (extra d x) (w-1))
    (min (dig (extra d y) (w-1)) (dig (extra d z) (w-1)))))
def mask (a : Spec) (j : Nat) (up : Bool) :=
  active a j &&& col (fun w => if (if up then a.t < w else w < a.t) then H else 0)
def compareAt (a : Spec) (j : Nat) (up : Bool) (x y v : Nat) :=
  let p := src x + credits a
  let q := lab y + tolls a + v + ones 35
  let test := fun r => Nat.beq (mask a j up &&&
    ge 35 (p + neg a*r) (q + pos a*r)) 0
  test (rise x) && test (rise y)
def bridge (a : Spec) (d : Data) (j x y z : Nat) :=
  let v := delta a d x y z
  compareAt a j true x z v && compareAt a j false z x v

def count (d : Data) (j : Nat) := d.cuts j % 65536
def start (d : Data) (j i : Nat) := (d.cuts j >>> (16*(i+1))) % 65536
def stop (j : Nat) := 5695-2*j
def line (a : Spec) (d : Data) (j i : Nat) :=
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
def header (d : Data) (j : Nat) :=
  Nat.beq (start d j 0) 0 && Nat.beq (start d j (count d j)) (stop j)
def chunk (a : Spec) (d : Data) (j lo n : Nat) :=
  loop (fun i => line a d j (lo+i)) n
def row (a : Spec) (d : Data) (j : Nat) :=
  header d j && chunk a d j 0 (count d j)
def block (a : Spec) (d : Data) (j n : Nat) :=
  loop (fun i => row a d (j+i)) n
end E612.Odd.Weave
