import CoralCloth
import LakeStage
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

def wall (r x L : Int) := max (16*(3*x-10*r)) (6*(2*x-5*L-5*(r-1)))
def arch (r x L : Int) := 3*x-11*L-11*(r-2)
def slope (r x L : Int) : Int :=
  if 11*r<2*x then (if 0<arch r x L then 270 else 246) else
  if 0<arch r x L then 174 else
  if 0<wall r x L then 150 else
  if 9*r<4*x then 126 else
  if 8*r<5*x then 118 else
  if r<x then 111 else 102

theorem orderFlags (hr : 16≤r) (l : 1≤L) :
    (0<arch r x L → 0<wall r x L) ∧ (0<wall r x L → 9*r<4*x) ∧
    (10*r<3*x → 0<wall r x L) := by
  unfold arch wall;omega

theorem independent (hr : 16≤r) (l : 1≤L) :
    slope r x L = 102 + (if r<x then 9 else 0) + (if 8*r<5*x then 7 else 0) +
      (if 9*r<4*x then 8 else 0) + (if 0<wall r x L then 24 else 0) +
      (if 0<arch r x L then 24 else 0) + (if 11*r<2*x then 96 else 0) := by
  have:=orderFlags (x:=x) hr l
  unfold slope
  (repeat' split) <;> omega

theorem bounds (hr : 16≤r) (l : 1≤L) :
    102≤slope r x L ∧ slope r x L≤270 ∧
    (r<x → 111≤slope r x L) ∧ (8*r<5*x → 118≤slope r x L) ∧
    (9*r<4*x → 126≤slope r x L) ∧ (0<wall r x L → 150≤slope r x L) ∧
    (0<arch r x L → 174≤slope r x L) ∧ (11*r<2*x → 246≤slope r x L) := by
  have:=orderFlags (x:=x) hr l
  unfold slope
  (repeat' split) <;> omega

theorem upperSlope (hr : 16≤r) (l : 1≤L) :
    (2*x≤11*r → slope r x L≤174) ∧
    (2*x≤11*r → arch r x L≤0 → slope r x L≤150) ∧
    (wall r x L≤0 → slope r x L≤126) ∧
    (4*x≤9*r → slope r x L≤118) ∧ (5*x≤8*r → slope r x L≤111) ∧
    (x≤r → slope r x L≤102) := by
  have:=orderFlags (x:=x) hr l
  unfold slope
  (repeat' split) <;> omega
end E612.Lagoon
