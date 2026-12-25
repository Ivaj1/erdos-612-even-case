import Odd.JointCore

/-! Coupons at low caps are centred on a linear function of the other
two coordinates. The displacement of that centre over a row is small. -/
namespace E612.Odd.Shear
open E612.Words E612.Odd.Adaptive
open Joint (Spec single edge)

def rate (a : Spec) := if a.t = 9 then 235 else 200
def spanCost (a : Spec) := if a.t = 9 then 460000 else 415000

def checkOne (a : Spec) (i j k h d g w : Nat) : Bool :=
  let u := a.t-w
  let b := 2*dig g (w-1)
  let m := spanCost a+u*33423
  let z := a.budget+a.credit w
  Nat.blt (single a w) j ||
    (Nat.ble (b + (i+h)*rate a) (m+z+k*rate a) &&
     Nat.ble (z+2*u*d+(k+h)*rate a) (m+b+i*rate a))

def band (a : Spec) (i j k h d g : Nat) : Bool :=
  loop (fun x => checkOne a i j k h d g (x+1)) (a.t-1)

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
end E612.Odd.Shear

namespace E612.Odd.Shear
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

end E612.Odd.Shear
