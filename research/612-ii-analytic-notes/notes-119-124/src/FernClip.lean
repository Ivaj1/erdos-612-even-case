import FernCeil
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable (e : Spin r T h g a b z p q u v)
include e

theorem liftFloor :
    base r T≤360*T*(q-9)+max (base r T) (raw T g z v) := by
  have t:=e.ht;have r0:=e.hr;have q0:=e.hq
  by_cases l : 9≤q
  · have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤q-9 by omega)
    have :=Int.le_max_left (base r T) (raw T g z v)
    grind
  have k:=e.sum;have l1:=e.next;have :=e.lg
  have w0:=e.hv;have f:=e.east;have gg:=e.og
  have y0:=Int.mul_nonneg (show 0≤r+4-g by omega) (show 0≤q by omega)
  have y : b≤2*r*q := by
    by_cases ty : b≤2*r*q
    · exact ty
    have :=Int.mul_le_mul_of_nonneg_right w0 (show 0≤b-(T+1)*q by rw [t];grind)
    have : b≤(T+1)*q:=by grind
    rw [t] at this;grind
  have z1:=Int.mul_le_mul_of_nonneg_left (show q≤8 by omega) (show 0≤2*r by omega)
  have :=(bound r0 t e.lg gg e.hz w0).1
  have :=Int.mul_nonneg (show 0≤T by omega)
    (show 0≤118*z-6*r-32*(v-1)+360*(q-9)-132*r by omega)
  have :=Int.le_max_right (base r T) (raw T g z v)
  unfold base at *
  grind

theorem lowerRoof :
    min (roof r T (r+4-h)) (max (base r T) (raw T h a u)) ≤
         360*T*(q-9)+roof r T (r+4-g) := by
  have t:=e.ht;have r0:=e.hr;have p0:=e.hp;have k:=e.side
  have d:=Int.mul_le_mul_of_nonneg_left (Int.le_of_eq k) (show 0≤T by omega)
  by_cases l : 9≤p
  · have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤p-9 by omega)
    exact Int.le_trans (Int.min_le_left _ _) (by unfold roof;grind)
  have :=e.oh;have :=e.og;have :=e.lh
  have w0:=e.hu;have f:=e.west
  have y0:=Int.mul_nonneg (show 0≤r+4-h by omega) (show 0≤p by omega)
  have y : a≤2*r*p := by
    by_cases ty : a≤2*r*p
    · exact ty
    have :=Int.mul_le_mul_of_nonneg_right w0 (show 0≤a-(T+1)*p by rw [t];grind)
    have : a≤(T+1)*p:=by grind
    rw [t] at this;grind
  have z1:=Int.mul_le_mul_of_nonneg_left (show p≤8 by omega) (show 0≤2*r by omega)
  have :=(bound r0 t e.lh e.oh e.ha w0).2
  have :=Int.mul_nonneg (show 0≤T by omega)
    (show 0≤132*r+360*(9*r-(r+4-h)+p-9)-(131*a+15*(r+3)) by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤9*r-(r+4-h)+p-9 by omega)
  refine Int.le_trans (Int.min_le_right _ _) (Int.max_le.mpr ⟨?_,?_⟩)
  all_goals unfold roof;try unfold base
  all_goals grind

theorem clip :
    value r (r+4-h) a u ≤ 360*(2*r-1)*(q-9)+value r (r+4-g) z v := by
  have ht:=e.ht
  have :=rotate e;have :=liftFloor e;have :=lowerRoof e
  unfold value
  dsimp only
  rw [←ht,show r+4-(r+4-h)=h by omega,show r+4-(r+4-g)=g by omega]
  omega
end E612.Fern
