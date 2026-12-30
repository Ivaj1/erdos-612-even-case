import FernContact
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

theorem compare :
  T*((14-p)*(16*(q-14)+1)+70*(v-1))+coin T h u ≤
  360*T*(q-9) + raw T g z v - raw T h a u := by
  have hr:=e.hr;have ht:=e.ht;have hv:=e.hv
  have a1:=contact e
  have a2:=(coins (g:=g) (by omega : 1≤T) hv).2
  have a3:=Int.mul_le_mul_of_nonneg_left e.lg (show 0≤v by omega)
  have a4:=Int.mul_nonneg (show 0≤T by omega) (show 0≤v by omega)
  have a5 :=Int.mul_le_mul_of_nonneg_left (Int.le_of_eq e.side) (show 0≤T by omega)
  have a6 :=Int.mul_le_mul_of_nonneg_left (Int.le_of_eq e.next) (show 0≤T by omega)
  unfold raw;grind

theorem shortPay (lo : q≤13) (hi : p≤13) :
    raw T h a u ≤ 360*T*(q-9) + raw T g z v := by
  have ht:=e.ht;have hr:=e.hr;have hv:=e.hv;have hu:=e.hu
  have k:=compare e
  have cc:=(coins (g:=h) (by omega : 1≤T) hu).1
  rcases below e lo hi with l|l
  · subst p
    by_cases a0 : q=13
    · obtain ⟨x1,x2⟩:=corner e a0 rfl
      rw [coin,ite_eq_left x1] at k
      have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤32*(u-1)+70*(v-1)-15 by omega)
      subst q;grind
    obtain ⟨x1,x2⟩:=edgeLeft e (by omega) rfl
    rw [coin,ite_eq_left x1] at k
    have :=Int.mul_nonneg (show 0≤T by omega)
       (show 0≤32*(u-1)+70*(v-1)+16*(q-14)+1 by omega)
    grind
  subst q
  by_cases a0 : p=13
  · obtain ⟨x1,x2⟩:=corner e rfl a0
    rw [coin,ite_eq_left x1] at k
    have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤32*(u-1)+70*(v-1)-15 by omega)
    subst p;grind
  have :=edgeRight e rfl (by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤70*(v-1)-15*(14-p) by omega)
  grind
end E612.Fern
