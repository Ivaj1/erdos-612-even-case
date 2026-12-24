import Layer.Words

/-! A dyadic checker for multiplier nine. The vertices are stored only in
the sorted sector. The other five sectors use rotations and reflections.
A refinement node lists bit offsets to the children in its local bank. -/
namespace E612.Odd.Adaptive
open E612.Words

def loop (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && loop f n

def assemble (size : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => assemble size g i + (g i <<< (24*(size*i)))

def across (s : Nat) (g : Nat → Nat) :=
  let v := assemble 1 g s
  assemble s (fun _ => v) s

def down (s : Nat) (g : Nat → Nat) := assemble s (fun w => ones s * g w) s

def X := across 36 (· + 1)
def Y := down 36 (· + 1)
def packed (f : Nat → Nat → Nat) :=
  assemble 1 (fun k => f (k%36+1) (k/36+1)) 1296
def u (k : Nat) := k%36+1
def w (k : Nat) := k/36+1
def pairCap (a b : Nat) := if a = 36 then 262143 else 5696*(a*b)/27
def T := packed pairCap
def M := packed min
def O := down 36 (fun k => 5696*(k+1)/27)
def Bn := ones 1296
def bonus := down 36 (fun k => if k+1 = 9 then 1 else 0)
def F := ge 1296 (Bn*35) Y
def allowed (i j b : Nat) :=
  F &&& ge 1296 O (Bn*j) &&& ge 1296 T (Y*i + X*j + M*b)

def rep (s h : Nat) := assemble s (fun _ => 1) h
def mat := rep 36 35 * (B-1)
def head (x : Nat) := rep 36 36 * x
def tail (x : Nat) := ones 36 * (mat &&& (rep 35 36 * x))
def lab (x : Nat) := cut 35 1048575 x
def ok (x : Nat) := Nat.beq (ones 35 * H &&& ge 35 x (ones 35 * 902422)) 0

def test (i j b d x y : Nat) : Bool :=
  Nat.ble 33423 d && Nat.ble d 131071 && ok y &&
  Nat.beq (Bn*H &&& allowed i j b &&&
    ge 1296 (head x + Bn*(9*d)) (tail y + Y*d + bonus)) 0

def sector (P : Nat → Nat) (i j : Nat) := dig (cut 1 8388607 (P i >>> (24*j))) 0

def V (P : Nat → Nat) (i j k : Nat) : Nat :=
  if i = j ∨ j = k ∨ i = k then 7000000
  else if i < j then
    if j < k then sector P i j else if i < k then 14000000 - sector P i k else sector P k i
  else if i < k then 14000000 - sector P j i
  else if j < k then sector P j k else 14000000 - sector P k j

def tri (s a b c x y : Nat) :=
  if s = 0 then Nat.beq (x+c) (65536+b) && Nat.beq (y+a) (65536+c)
  else Nat.beq (x+b) (65536+c) && Nat.beq (y+c) (65536+a)

def scalar (P : Nat → Nat) (i j k s x y : Nat) : Bool :=
  tri s (V P (i+1-s) (j+s) (k+s)) (V P (i+s) (j+1-s) (k+s))
    (V P (i+s) (j+s) (k+1-s)) x y

def seg (P : Nat → Nat) (i j n : Nat) := cut n 8388607 (P i >>> (24*j))

def line (P : Nat → Nat) (i j b n x y : Nat) : Bool :=
  let v := seg P (i+b) (j+b) n
  let a := seg P (i+1-b) (j+b) n
  let c := seg P (i+b) (j+1-b) n
  let m := ones n
  if b = 0 then Nat.beq (m*x+v) (m*65536+c) && Nat.beq (m*y+a) (m*65536+v)
  else Nat.beq (m*x+c) (m*65536+v) && Nat.beq (m*y+v) (m*65536+a)

def lower (s h a b : Nat) := s*h-a-b
def len (s h a b : Nat) := min h ((s+1)*h-a-b) - lower s h a b

def flat (P : Nat → Nat) (i j k s h x y : Nat) : Bool :=
  if h = 1 then scalar P i j k s x y
  else Nat.ble (i+h) j && Nat.ble (j+h) k && loop (fun a =>
    line P (i+a) (j+lower s h a 0) 0 (len s h a 0) x y &&
    line P (i+a) (j+lower s h a 1) 1 (len s h a 1) x y) h

def leaf (P : Nat → Nat) (i j k s h z : Nat) : Bool :=
  let a := z%131072
  let b := (z >>> 17)%131072
  let c := (z >>> 34)%131072
  let X := lab (z >>> 51)
  let Y := lab (z >>> 891)
  let Z := lab (z >>> 1731)
  Nat.beq (a+b+c) 196608 && flat P i j k s h a b &&
    test k i (h*s) a Z X && test i j (h*s) b X Y && test j k (h*s) c Y Z

def node (P : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,i,j,k,s,_,z => if i ≤ j ∧ j ≤ k then leaf P i j k s 1 (z >>> 1) else true
  | r+1,i,j,k,s,h,z =>
    if i ≤ j ∧ j ≤ k then
      if z%2 = 0 then leaf P i j k s h (z >>> 1)
      else
        let d := h/2
        let a := (1-s)*d
        let b := s*d
        node P r (i+a) (j+b) (k+b) s d (z >>> 64) &&
        node P r (i+b) (j+a) (k+b) s d (z >>> ((z >>> 1)%2097152)) &&
        node P r (i+b) (j+b) (k+a) s d (z >>> ((z >>> 22)%2097152)) &&
        node P r (i+b) (j+b) (k+b) (1-s) d (z >>> ((z >>> 43)%2097152))
    else true

def root (P : Nat → Nat) (i j s z : Nat) :=
  node P 4 (16*i) (16*j) (16*(177-i-j-s)) s 16 z

def anchors (P : Nat → Nat) (i : Nat) : Bool :=
  Nat.beq (sector P i i) 7000000 &&
    (if (2848-i)%2 = 0 then Nat.beq (sector P i ((2848-i)/2)) 7000000 else true)

def batch (P : Nat → Nat) (i j s n : Nat) (bank : Nat → Nat) : Bool :=
  loop (fun k => root P i (j+(s+k)/2) ((s+k)%2) (bank k)) n
end E612.Odd.Adaptive
