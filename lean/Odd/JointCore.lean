import Odd.AdaptiveCollect

/-! Joint displacement bounds at a specified rank. We use the
fine coordinates and the geometry of Odd.AdaptiveCore in both charts. -/
namespace E612.Odd.Joint
open E612.Words E612.Odd.Adaptive

structure Spec where
  t : Nat
  q : Nat
  start : Nat

def Spec.budget (a : Spec) := (36-a.t)*33423
def Spec.distance (a : Spec) (w : Nat) := (w-a.t)+(a.t-w)
def Spec.loss (a : Spec) (w : Nat) :=
  a.budget + (a.t-w)*131071 - (w-a.t)*33423
def Spec.credit (a : Spec) (w : Nat) :=
  (a.loss w * a.distance w + a.q - 1)/a.q

def Spec.radius (ρ : Spec) := ρ.q + 36
def Spec.shift (ρ : Spec) := 3*(ρ.radius+36)+1

/-- A necessary bound at every rank above the specified start.
The two fractions correspond to infinite rank and to the first rank. -/
def cap (a : Spec) (b z v : Nat) :=
  max (5696*b/(3*a.t))
    ((17088*a.start*b + 2848*a.shift*z + 8544*a.radius*v)/(9*a.t*a.start+3*a.shift))

def single (a : Spec) (q : Nat) := cap a q 1 1

def joint (a : Spec) (p q : Nat) := cap a (p*q) (p+q) (max p q)

def ceiling (a : Spec) (p q : Nat) :=
  if p = 36 then 262143 else min 262143 (joint a p q)

def pairs (a : Spec) := packed (ceiling a)
def singles (a : Spec) := down 36 (fun k => min 262143 (single a (k+1)))
def grant (a : Spec) := down 36 (fun k => a.credit (k+1))

def valid (a : Spec) (i j b : Nat) :=
  F &&& ge 1296 (singles a) (Bn*j) &&& ge 1296 (pairs a) (Y*i + X*j + M*b)

def within (a : Spec) (y : Nat) := Nat.beq (ones 35 * H &&& ge 35 y (ones 35 * (a.budget+1))) 0

def edge (a : Spec) (i j b d x y : Nat) : Bool :=
  Nat.ble 33423 d && Nat.ble d 131071 && within a y &&
  Nat.beq (Bn*H &&& valid a i j b &&&
    ge 1296 (head x + Bn*(a.t*d) + grant a) (tail y + Y*d + Bn)) 0

def leaf (g : Spec) (P : Nat → Nat) (i j k s h z : Nat) : Bool :=
  let a := z%131072
  let b := (z >>> 17)%131072
  let c := (z >>> 34)%131072
  let X := lab (z >>> 51)
  let Y := lab (z >>> 891)
  let Z := lab (z >>> 1731)
  Nat.beq (a+b+c) 196608 && flat P i j k s h a b &&
    edge g k i (h*s) a Z X && edge g i j (h*s) b X Y && edge g j k (h*s) c Y Z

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
end E612.Odd.Joint

namespace E612.Odd.Joint
open E612.Odd.Adaptive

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

end E612.Odd.Joint
