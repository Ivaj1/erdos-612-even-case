import Odd.DirectCheck

/-!
An enlarged box with two packed debt surfaces. The intermediate surface Q
bounds every feasible source, independently of the length of the move.
This factors the test over excesses and shifts as a sum of two loops.
-/
namespace E612.Odd.Table.Dilate
open Words
variable (T : Table)

def base := T.R - 2*T.U
def start (w : ℕ) := base T + w + min w (T.h/2)
def count (w : ℕ) := (w - T.h/2) + (T.h/2 - w) + 1

def shift (i w v : Nat) : Nat :=
  let a := T.cost (next i) w
  let z := T.R - v
  cut T.N 127 (if i = 0 then a >>> (24*z)
    else if i = 1 then a >>> (24*(T.R*z))
    else a <<< (24*((T.R+1)*z)))

def pair (i w u : Nat) :=
  ge T.N (T.const (T.R*w+T.R*u+T.k*u*w+max u w))
    (T.C i*w+T.C (next i)*u+T.const 1)

def upper (i w u : Nat) : Bool :=
  T.empty (pair T i w (u+1) &&&
    ge T.N (T.A i (u+1)) (Four.Q T i w + T.const 1))

def lower (i w l : Nat) : Bool :=
  let v := start T w+l
  T.empty (ge T.N (T.C i) (T.const (T.R+1)) &&&
    ge T.N (T.C (next i)) (T.const (T.R+1)) &&&
    ge T.N (T.const (T.R + T.k*w)) (T.C (next i)) &&&
    ge T.N (T.const (2*T.R + v)) (T.S i + T.const 1) &&&
    ge T.N (Four.Q T i w + T.const T.h) (shift T i w v + T.const (2*w+1)))

def row (i w : Nat) : Bool :=
  T.empty (ge T.N (T.A i w) (T.const (T.M+1))) &&
  (List.range T.U).all (upper T i w) &&
  (List.range (count T w)).all (lower T i w)

structure Checked : Prop where
  size : Four.shape T = true
  grid : T.grid = true
  rows : ∀ i < 3, ∀ w < T.U, row T i (w+1) = true

end E612.Odd.Table.Dilate
