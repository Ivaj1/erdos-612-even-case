import AscentLoop
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem sq (a : Int) : 0≤a*a := by
  by_cases c : 0≤a
  · exact Int.mul_nonneg c c
  exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem square (h : 0<x) (g : 0≤z) (l : 3*x≤z) (e : y=z+q-x) (a : 1≤q) :
    (234*z-130*x)*q≤9*z*q*q+9*169*y := by
  have t:=Int.mul_nonneg (show 0≤x by omega) (show 0≤9*z-25*x by omega)
  have :=Int.mul_nonneg (show 0≤q by omega) g
  have c : (9*z-5*x)*(9*z-5*x)≤81*z*y := by rw [e];grind
  have d : 0≤(9*z*q-13*(9*z-5*x))*(9*z*q-13*(9*z-5*x)) := sq _
  apply Int.le_of_mul_le_mul_left (a:=9*z) _ (by omega)
  grind

theorem tangent (a : 0<x) (l : 3*x≤d-z) (e : y=d+q-x-z)
    (b : 1≤q) (c : 1≤w) (m : 1≤z) (f : w*y+q*z≤2*r*q*w) :
    234*d-130*x-3042*r≤9*((d-z)*q+z*w) := by
  have u :=square (y:=y) a (show 0≤d-z by omega) l (by omega) b
  have j :=Int.mul_le_mul_of_nonneg_right u (show 0≤w by omega)
  have k :=Int.mul_nonneg (show 0≤z*q by exact Int.mul_nonneg (by omega) (by omega))
    (sq (w-13))
  apply Int.le_of_mul_le_mul_right (a:=q*w) _ (Int.mul_pos (by omega) (by omega))
  grind

theorem adjust (a : 0<x) (g : 7*r≤d-z) (e : y=d+q-x-z)
    (b : 1≤q) (p : q*x+y≤2*r*q) (h : 45≤r) :
    x*(139-9*q)≤89*r := by
  by_cases v : 139-9*q≤0
  · have :=Int.mul_nonneg (show 0≤x by omega) (show 0≤9*q-139 by omega);grind
  have u : (q-1)*x≤(2*(q-1)-5)*r := by grind
  have :=Int.mul_le_mul_of_nonneg_right u (show 0≤139-9*q by omega)
  have :=Int.mul_nonneg (show 0≤r by omega) (sq (q-7))
  have v0 : 1<q := by
    by_cases c : q=1
    · subst q;grind
    omega
  apply Int.le_of_mul_le_mul_left (a:=q-1) _ (by omega)
  grind
end E612.Ascent
