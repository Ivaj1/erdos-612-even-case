import CanopyHead
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable (g0 : Track r w lev)
include g0

theorem jumpBig (h : long w (r-6) n (m+3)) (l0 : n+2≤m)
    (b0 : passes r w lev b n) : ready r w lev b (m+3) := by
  have hr:=g0.hr
  have z:=bulk g0 h l0
  obtain ⟨x,y,_,j⟩:=h
  refine finish g0 y (j _ (by omega) (by omega)) ?_
  have d:=(g0.check n).2.1
  have e:=(g0.check (n+1)).2.1
  have f:=(g0.check m).2.1
  have g:=(g0.check (m+1)).2.1
  have s:=j (n+3) (by omega) (by omega)
  have t0:=j m (by omega) (by omega)
  have :=(g0.good (m+2)).2.2.1;have :=(g0.good (n+2)).1;have :=(g0.good n).1
  have a0:=top hr (g0.good n).1 x (g0.good (n+1)).1 (g0.good (n+1)).2.2.1 (by omega)
  unfold mark at s t0
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have :=Int.mul_le_mul_of_nonneg_left (show
    (w n).a+2*(r+4-(w n).a)+(w (n+1)).u-1≤
      (w (n+2)).u+(w (m+1)).u+(w (m+3)).u+16+(w (m+3)).a-(w (m+3)).u
      by omega) (Int.le_of_lt (rates hr).2.2.2.2)
  unfold passes at b0
  unfold bal at *
  grind

theorem cross (h : long w (r-6) n l) (v : passes r w lev b n) :
    ready r w lev b l := by
  by_cases e : l=n+4
  · subst l;exact jumpFour g0 h v
  have :=h.2.2.1
  let m:=l-3
  have z : l=m+3:=by unfold m;omega
  rw [z] at h ⊢
  exact jumpBig g0 h (by omega) v

theorem journey (j0 : Ledger w lev M (r-6) V0 W0 n l z)
    (v : ready r w lev b n) : passes r w lev b l := by
  induction j0 with
  | done f a x y h =>exact route g0 h f a x y v
  | @addGap i j k m e f a h u _ ih =>
    have w1:=route g0 h f a u.1 (u.2.2.2 _ (by omega) (by have :=u.2.2.1;omega)) v
    exact ih (cross g0 u w1)
end E612.Canopy
