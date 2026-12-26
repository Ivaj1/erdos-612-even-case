import Odd.JointCore

/-! A two-sided range for both the label and its value after adding
the signed rise. The same 35 lanes test all target excesses. The geometry,
local edge tests and dyadic subdivision come from Joint and Shear. -/
namespace E612.Odd.Prism
open E612.Words E612.Odd.Adaptive
open Joint (Spec single edge)

def reach (a : Spec) := if a.t = 9 then 13200 else 1160
def bias (a : Spec) := if a.t = 9 then 131000 else 105000
def rate (a : Spec) (w : Nat) := if w < a.t then (if a.t = 9 then 220 else 200) else 0
def price (a : Spec) (w : Nat) :=
  let p := 3*reach a*a.credit w / (2*a.distance w)
  (if w<a.t then p-bias a else p+bias a)-100-rate a w
def money (a : Spec) (w : Nat) := a.budget+a.credit w
def top (a : Spec) (w : Nat) :=
  let hi := money a w+price a w
  if w<a.t then hi+(a.t-w)*33423
  else max (2*price a w) (hi-(w-a.t)*(if a.t=9 then 64000 else 76000))
def both (a : Spec) (w : Nat) := a.t < w ∧ 2*price a w < top a w
instance (a : Spec) (w : Nat) : Decidable (both a w) := by unfold both; infer_instance

def base (a : Spec) (w : Nat) :=
  2*money a w+400000-top a w-2*(w-a.t-18)*33423
def gap (a : Spec) (w : Nat) := top a w-2*price a w
def rim (a : Spec) (w : Nat) := 2*money a w+2*price a w-top a w
def pos (a : Spec) (w : Nat) := 2*min (w-a.t) 18
def neg (a : Spec) (w : Nat) := 2*(a.t-w)

def col (f : Nat → Nat) := assemble 1 (fun i => f (i+1)) 35
def mark (a : Spec) := col (fun w => if w=a.t then 0 else H)
def full (a : Spec) := col (fun w => if both a w then H else 0)
def gate (a : Spec) (j : Nat) :=
  mark a &&& ge 35 (col (fun w => min 262143 (single a w))) (ones 35*j)

def band (a : Spec) (i j k h d g : Nat) : Bool :=
  let r := col (rate a)
  let two := 2*g
  let pay := two + col (pos a)*d
  let use := gate a j
  let extra := use &&& full a
  Nat.beq (use &&& ge 35 (two + r*(i+h)) (col (top a) + r*k + ones 35)) 0 &&
  Nat.beq (use &&& ge 35 (col (base a) + col (neg a)*d + r*(k+h))
    (pay + r*i + ones 35*400001)) 0 &&
  Nat.beq (extra &&& ge 35 (col (gap a)) (two + ones 35)) 0 &&
  Nat.beq (extra &&& ge 35 pay (col (rim a) + ones 35)) 0

def leaf (g : Spec) (P : Nat → Nat) (i j k s h z : Nat) : Bool :=
  let a := z%131072
  let b := (z >>> 17)%131072
  let c := (z >>> 34)%131072
  let X := lab (z >>> 51)
  let Y := lab (z >>> 891)
  let Z := lab (z >>> 1731)
  Nat.beq (a+b+c) 196608 && flat P i j k s h a b &&
    edge g k i (h*s) a Z X && edge g i j (h*s) b X Y && edge g j k (h*s) c Y Z &&
    band g k i j h a X && band g i j k h b Y && band g j k i h c Z

def node (g : Spec) (P : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,i,j,k,s,_,z => if i ≤ j ∧ j ≤ k then leaf g P i j k s 1 (z >>> 1) else true
  | r+1,i,j,k,s,h,z =>
    if i ≤ j ∧ j ≤ k then
      if z%2 = 0 then leaf g P i j k s h (z >>> 1)
      else
        let d := h/2
        let a := (1-s)*d
        let b := s*d
        node g P r (i+a) (j+b) (k+b) s d (z >>> 64) &&
        node g P r (i+b) (j+a) (k+b) s d (z >>> ((z >>> 1)%2097152)) &&
        node g P r (i+b) (j+b) (k+a) s d (z >>> ((z >>> 22)%2097152)) &&
        node g P r (i+b) (j+b) (k+b) (1-s) d (z >>> ((z >>> 43)%2097152))
    else true

def root (g : Spec) (P : Nat → Nat) (i j s z : Nat) :=
  node g P 4 (16*i) (16*j) (16*(177-i-j-s)) s 16 z

def batch (g : Spec) (P : Nat → Nat) (i j s n : Nat) (bank : Nat → Nat) : Bool :=
  loop (fun k => root g P i (j+(s+k)/2) ((s+k)%2) (bank k)) n
end E612.Odd.Prism

namespace E612.Odd.Prism
open E612.Odd.Adaptive
open Joint (Spec)

def Span (g : Spec) (P : Nat → Nat) (i a b : Nat) :=
  ∀ m : Nat, a ≤ m → m < b → ∃ z, root g P i (i+m/2) (m%2) z = true

theorem part (g : Spec) (P : Nat → Nat) (i a n : Nat) (f : Nat → Nat)
    (h : batch g P i (i+a/2) (a%2) n f = true) : Span g P i a (a+n) := by
  intro m h₁ h₂
  unfold batch at h
  have hh := atIndex h (show m-a < n by omega)
  refine ⟨f (m-a), ?_⟩
  rw [show i+m/2 = i+a/2+(a%2+(m-a))/2 by omega,
      show m%2 = (a%2+(m-a))%2 by omega]
  exact hh

variable {g : Spec} {P : Nat → Nat} {i a b c : Nat}

theorem join (h : Span g P i a b) (nextPart : Span g P i b c) : Span g P i a c := by
  intro m lo hi
  by_cases hm : m < b
  · exact h m lo hm
  exact nextPart m (by omega) hi

def Rows (g : Spec) (P : Nat → Nat) (n : Nat) :=
  ∀ i < n, Span g P i 0 (178-3*i)

theorem empty (g : Spec) (P : Nat → Nat) : Rows g P 0 := by intro i hi; omega
theorem append (h : Rows g P i) (nextPart : Span g P i 0 (178-3*i)) : Rows g P (i+1) := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ nextPart
  exact h j (by omega)

end E612.Odd.Prism
