import HalfCore
/-! Gain of at least two on a removable block of at most three high vertices.
The exact contacts, not just the pair constraints, are needed in the new step.
-/
namespace E612.Discharge
open HalfCore
set_option maxHeartbeats 2300000
set_option linter.unusedVariables false
variable {r d x y z a b c : Int}

theorem exactSide {B Y Z m : Int}
    (hb : 1≤b) (e : Contact r Y B Z y b z m) (h : r*b<B) (lt : b<y) :
    Y-r*y < b-y := by
  obtain ⟨_,q,_,c⟩ := e
  have k : r+1≤m := by
    by_cases g : m≤r
    · have := Int.mul_nonneg (show 0≤r-m by omega) (show 0≤b by omega)
      grind
    omega
  have := Int.mul_nonneg (show 0≤m-r-1 by omega) (show 0≤y-b by omega)
  have : Y-(2*r-m)*y ≤ max 0 (Y-(2*r-m)*y) := by omega
  have : 0 ≤ max 0 (Z-(2*r-m)*z) := by omega
  grind

theorem twoSlack (hr : 2≤r) (ha : 1≤a) (hb : 1≤b) (hy : 1≤y)
    (l : r*(a-z)≤y-b-2) (m : r*(b-x)≤y-a-2) :
    a+b+2≤x+y+z := by
  by_cases f : x+y+z≤a+b+1
  · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤a+b+1-x-y-z by omega)
    have := Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤y-1 by omega)
    grind
  omega

-- Two full units on the first two pairs, or two on the first three.
-- The contact at the middle high is used independently on both sides.
theorem strictDoor {X A Y B Z C : Int}
    (hr : 2≤r)
    (eqA : X+A+Y=d+a) (eqY : A+Y+B=d+y)
    (eqB : Y+B+Z=d+b) (eqZ : B+Z+C=d+z)
    (l : X<r*x) (m : Y<r*y) (v : Z<r*z) (p : r*a<A) (q : r*b<B) (s : r*c<C)
    (left : b<y → Y-r*y<b-y) (right : b<z → Z-r*z<b-z) :
    a+b+c+2≤x+y+z ∨ a+b+2≤x+y := by
  by_cases e : a+b+2≤x+y
  · exact .inr e
  have g := (across eqA eqY eqB l p q v).2
  have ya : y≤a := by
    by_cases h : a<y
    · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤b-x by omega)
      grind
    omega
  have az : a<z := by
    by_cases h : z≤a
    · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤a-z by omega)
      have w : b-z<Z-r*z := by grind
      omega
    omega
  by_cases f : x+y+z≤a+b+c+1
  · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤a+b+c+1-x-y-z by omega)
    have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤z-a-1 by omega)
    have w : b-y≤Y-r*y := by grind
    omega
  omega

variable {H L A X : Seq} {n i : Nat}
structure Exact (r d : Int) (H L A X : Seq) (n : Nat) : Prop extends Chain r d H L A X n where
  slot : ∀ j, j<n → (H j<L j → X j-r*L j<H j-L j) ∧
    (H j<L (j+1) → X (j+1)-r*L (j+1)<H j-L (j+1))

theorem first (u : Exact r d H L A X n) (h : i+3≤n) :
    H i+H (i+1)+H (i+2) + 2≤ L i+L (i+1)+L (i+2) ∨ H i+H (i+1)+2≤ L i+L (i+1) :=
  strictDoor (d:=d) u.rank
    (u.odd i (by omega)) (u.even i (by omega)) (u.odd (i+1) (by omega))
    (u.even (i+1) (by omega)) (u.neg i (by omega)) (u.neg (i+1) (by omega))
    (u.neg (i+2) (by omega)) (u.pos i (by omega)) (u.pos (i+1) (by omega))
    (u.pos (i+2) (by omega)) (u.slot (i+1) (by omega)).1 (u.slot (i+1) (by omega)).2

theorem last (u : Exact r d H L A X n) (h : i+3≤n) :
    H (i+2)+H (i+1)+H i + 2≤ L (i+3)+L (i+2)+L (i+1) ∨ H (i+2)+H (i+1)+2≤ L (i+3)+L (i+2) :=
  strictDoor (d:=d) u.rank
    (by have := u.odd (i+2) (by omega); simp only [Nat.add_assoc,Nat.reduceAdd] at *; omega)
    (by have := u.even (i+1) (by omega); simp only [Nat.add_assoc,Nat.reduceAdd] at *; omega)
    (by have := u.odd (i+1) (by omega); simp only [Nat.add_assoc,Nat.reduceAdd] at *; omega)
    (by have := u.even i (by omega); omega)
    (u.neg (i+3) h) (u.neg (i+2) (by omega)) (u.neg (i+1) (by omega))
    (u.pos (i+2) (by omega)) (u.pos (i+1) (by omega)) (u.pos i (by omega))
    (u.slot (i+1) (by omega)).2 (u.slot (i+1) (by omega)).1
end E612.Discharge
namespace E612.Discharge
open HalfCore
variable {r d : Int} {H L A X : Seq} {n i : Nat}
theorem two (u : Exact r d H L A X n) (len : i+2≤n) :
    gain H L i 2 ≤ -2 := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) len)
  have := twoSlack u.rank (u.hi i (by omega)) (u.hi (i+1) (by omega))
    (u.lo (i+1) (by omega)) f g
  simp only [gain,Nat.add_assoc,Nat.reduceAdd]
  omega
end E612.Discharge
