import IvyPhase
namespace E612.Ivy
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {a : Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem nineWide (h0 : 16≤r) :
    Design r 9 13 (r+4) (r-6) (28*(2*r-1)) (28*(2*r-1)) 2 := by
  refine ⟨nine (by omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,.inr ⟨?_,?_⟩,?_,?_,?_⟩
  all_goals first | omega | grind | (unfold scale coeff;grind)

structure Jump (r t D0 x a b z y f p q s v : Int) : Prop where
  pos : 1≤x ∧ 1≤a ∧ 1≤b ∧ 1≤z ∧ 1≤y ∧ 1≤f
  extra : 1≤p ∧ 1≤q ∧ 1≤s ∧ 1≤v
  sides : x≤D0 ∧ y≤D0 ∧ D0<a ∧ D0<z
  core : a+b+z=t*(3*r-1)+q
  left : a=y+q-s
  right : z=x+q-p
  last : f=t*(3*r-1)+v-z-y
  top : a≤2*(t*(3*r-1))
  maxB : b≤2*r*q
  pairs : q*(a+z)≤(p+s)*(2*r*q-b)
  before : a*q+b*p≤2*r*p*q

theorem jumpIn (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (j : long w D0 n (n+4)) :
    Jump r t D0 (w n).a (w (n+1)).a (w (n+2)).a (w (n+3)).a (w (n+4)).a
      (w (n+5)).a (w (n+1)).u (w (n+2)).u (w (n+3)).u (w (n+4)).u := by
  obtain ⟨i,e,_,h⟩:=j
  have l:=h (n+1) (by omega) (by omega);have l0:=h (n+3) (by omega) (by omega)
  have k:=g0.check n;have u:=g0.check (n+1);have o:=g0.check (n+2);have d:=g0.check (n+3)
  have p:=Ash.pair k u;have b:=Ash.pair u o
  have :=k.2.1;have :=u.2.1;have :=o.2.1;have :=d.2.1
  have m:=(g0.good (n+2)).2.2.2.2.1
  have :=(g0.good (n+2)).2.2.2.2.2.2
  have :=Int.mul_le_mul_of_nonneg_right m (show 0≤(w (n+2)).u by
    have :=(g0.good (n+2)).2.2.1;omega)
  unfold mark at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  refine ⟨⟨(g0.good _).1,(g0.good _).1,(g0.good _).1,(g0.good _).1,
     (g0.good _).1,(g0.good _).1⟩,⟨(g0.good _).2.2.1,(g0.good _).2.2.1,
     (g0.good _).2.2.1,(g0.good _).2.2.1⟩,⟨i,e,by omega,by omega⟩,
     by omega,by omega,by omega,by omega,(g0.good _).2.1,by omega,?_,p⟩
  grind

theorem bothSides (e : Jump r t D0 x a b z y f p q s v) :
    b=t*(3*r-1)-x-y-q+p+s ∧ a+z=x+y+2*q-p-s := by
  have :=e.core;have :=e.left;have :=e.right;omega
end E612.Ivy
