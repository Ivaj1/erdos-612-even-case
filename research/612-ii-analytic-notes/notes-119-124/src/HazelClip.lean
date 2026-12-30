import HazelRotate
namespace E612.Hazel
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem bound (h0 : -15≤h) (h1 : h≤4) (a0 : 1≤a) (u0 : 1≤u) :
    10230*a-6075-6075-1890*(u-1) ≤raw h a u ∧ raw h a u≤11256*a+1620 := by
  have :=coins (g:=h) u0
  unfold raw
  by_cases h2 : 0≤h
  · have :=nonpos (a:=a) (by omega) h2
    have :=floorPhi (a:=a) (by omega) h2
    have :=Int.mul_le_mul_of_nonneg_left h1 (show 0≤a by omega)
    constructor <;> grind
  rw [full (show h≤a by omega)]
  have :=sqr h
  have :=Int.mul_nonneg (show 0≤15+h by omega) (show 0≤a by omega)
  have :=Int.mul_nonneg (show 0≤15+h by omega) (show 0≤15-h by omega)
  have :=Int.mul_nonneg (show 0≤ -h by omega) (show 0≤a by omega)
  constructor <;> grind

theorem ends (xi : 1≤x ∧ x≤5) (a0 : 1≤a) (u0 : 1≤u) :
    (min (roof x) (11040*a)≤value x a u ∧ 132480≤value x a u) ∧
      value x a u≤max 132480 (11256*a+1620) ∧ value x a u≤roof x := by
  have x1:=(bound (h:=5-x) (by omega) (by omega) a0 u0).2
  have :=nonpos (a:=a) (h:=5-x) (by omega) (by omega)
  have : coin (5-x) u≤1890*(u-1):=(coins u0).2
  unfold value raw roof
  unfold raw at x1
  rw [coin,ite_eq_right (show ¬5-x<0 by omega)] at x1 ⊢
  have :=(coins (g:=5-x) u0).1
  omega

variable (e : Spin h g a b z p q u v)
include e

theorem clip : value (5-h) a u≤30912*(q-10)+value (5-g) z v := by
  have k:=rotate e
  have j:=e.side;have l:=e.sum;have d:=e.next
  have x:=e.lh;have y:=e.lg;have t:=e.oh;have t1:=e.og;have p0:=e.hp;have q0:=e.hq
  have i:=e.hu;have j1:=e.hv
  have f : 132480≤30912*(q-10)+max 132480 (raw g z v):=by
    by_cases g0 : 10≤q
    · omega
    have b0 : b≤24*q:=by
      have :=e.east
      have :=Int.mul_nonneg (show 0≤5-g by omega) (show 0≤q by omega)
      by_cases k0 : b≤24*q
      · exact k0
      have :=Int.mul_le_mul_of_nonneg_right j1 (show 0≤b-24*q by omega)
      grind
    have :=(bound y t1 e.hz j1).1;omega
  have w : min (roof (5-h)) (max 132480 (raw h a u)) ≤30912*(q-10)+roof (5-g) := by
    unfold roof
    by_cases p1 : 10≤p
    · omega
    have a0 : a≤24*p:=by
      have :=e.west
      have :=Int.mul_nonneg (show 0≤5-h by omega) (show 0≤p by omega)
      by_cases k0 : a≤24*p
      · exact k0
      have :=Int.mul_le_mul_of_nonneg_right i (show 0≤a-24*p by omega)
      grind
    have :=(bound x t e.ha i).2;omega
  unfold value
  rw [show 5-(5-h)=h by omega,show 5-(5-g)=g by omega];omega
end E612.Hazel
