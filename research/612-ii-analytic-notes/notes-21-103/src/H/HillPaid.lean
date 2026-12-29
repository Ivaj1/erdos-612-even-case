import HillWalk
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

theorem paid (s : Word 9 r a u) (hr : 26≤r) (v : segment (chooseMark r a) i k)
    (l : 25*loss u i k≤2*spare r) :
    0≤Beam.fundIn r a i+charge (fee r u) i k+Beam.fundOut r a (i+3*k) := by
  by_cases j : charge (fee r u) i k<0
  · have b:=telescope s i k
    have t:=(route s v).2 j
    have e := terminal (A:=a (i+1)) hr (s.ha i)
    have f := terminal (A:=a (i+3*k)) hr (s.ha (i+3*k+1))
    have d := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show
        toward r a i + away r a (i+3*k)+25*loss u i k≤25*earn u i k+2*spare r by omega))
        (show 0≤3*(r:Rat)-1 by have := Rat.intCast_le_intCast.mpr hr;grind)
    unfold delta at b
    unfold toward away at d
    unfold Beam.fundIn Beam.fundOut
    grind
  have x : 0≤Beam.fundIn r a i := (Beam.money s.hr _ _).2.2
  have y : 0≤Beam.fundOut r a (i+3*k) := (Beam.money s.hr _ _).2.2
  grind

def Small (r : Int) (a u : Harbor.Seq) (n : Nat) := ∀ i k, k<n →
  ¬chooseMark r a i → chooseMark r a (i+3) →
  segment (chooseMark r a) (i+3) k → ¬chooseMark r a (i+6+3*k) →
  charge (fee r u) (i+3) k<0 → 25*loss u (i+3) k≤2*spare r

theorem test (s : Word 9 r a u) (hr : 26≤r) (h : Small r a u n) :
    Beam.OpenTest r a u n := by
  intro i k b f g v e j _ _ _
  exact paid s hr v (h i k b f g v e j)

theorem mean (s : Word 9 r a u) (hr : 26≤r) (d : Cycle.Period n a) (c : Cycle.Period n u)
   (pos : 0<n) (v : Small r a u n) : (n:Rat)*9*r≤Cycle.sum n (widths a) :=
  Beam.mean s d c pos (test s hr v)

open HalfCore

theorem nine (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (v : Small r a u n) : r*9*n≤HalfCore.total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  exact Beam.nine (by omega) pos pa pu ha hu tr cc (test a0 hr v)

end E612.Hill
