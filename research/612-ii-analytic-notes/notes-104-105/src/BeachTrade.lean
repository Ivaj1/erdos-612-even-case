import BeachSplit
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

variable {D O O' : Pt} {s : List Pt} {i₁ i₂ k l m : Int}

structure Shift (r t : Int) (C X Y Z U V D : Pt) (i₁ i₂ k l m : Int) : Prop where
  kmin : 1≤k
  ktop : k≤r
  lo : 1≤l
  lx : l≤k
  capL : l+C.k≤2*r
  mo : 1≤m
  mv : m≤r
  capR : m+D.k≤2*r
  y : width r t (Y.a-i₁)
  z : width r t (Z.a+i₁+i₂)
  w : width r t (U.a-i₂)
  first : X.a≤l*(X.u-i₁)
  second : Y.a-i₁≤(2*r-k)*(Y.u+i₂)
  middle : Z.a+i₁+i₂≤k*Z.u
  fourth : U.a-i₂≤r*(U.u+i₁)
  last : V.a≤m*(V.u-i₂)

theorem trade (h : Range r t)
    (left : flank r t A.a O.a xs C X)
    (right : flank r t B.a O'.a ys D V)
    (j₁ : Check r t C X Y) (j₂ : Check r t X Y Z) (j₃ : Check r t Y Z U)
    (j₄ : Check r t Z U V) (j₅ : Check r t U V D)
    (e : Shift r t C X Y Z U V D i₁ i₂ k l m) :
    detour r t A O (xs++[X,Y,Z,U,V]++ys.reverse) O' B := by
  have :=h.hr;have :=e.kmin;have :=e.ktop;have :=e.lo;have :=e.lx;have :=e.capL
  have :=e.mo;have :=e.mv;have :=e.capR
  have wx : width r t X.a:=⟨j₁.1.1,j₁.1.2.1⟩
  have wv : width r t V.a:=⟨j₅.1.1,j₅.1.2.1⟩
  obtain ⟨X',gx,ax,ux,kx⟩:=mkPoint h wx (times wx.1 e.first (by omega)) e.first (by omega)
  obtain ⟨Y',gy,ay,uy,ky⟩:=mkPoint h e.y (times e.y.1 e.second (by omega)) e.second (by omega)
  obtain ⟨Z',gz,az,uz,kz⟩:=mkPoint h e.z j₃.1.2.2.1 e.middle (by omega)
  obtain ⟨U',gu,au,uu,ku⟩:=mkPoint h e.w (times e.w.1 e.fourth (by omega)) e.fourth (by omega)
  obtain ⟨V',gv,av,uv,kv⟩:=mkPoint h wv (times wv.1 e.last (by omega)) e.last (by omega)
  have ll:=adjust left ax.symm gx (by omega)
  have rr:=adjust right av.symm gv (by omega)
  have h₁:=exactEdge gx left.2.1 gy (by omega) (by omega) (by have :=j₁.2.1;omega)
  have h₂:=exactEdge gy gx gz (by omega) (by omega) (by have :=j₂.2.1;omega)
  have h₃:=exactEdge gz gy gu (by omega) (by omega) (by have :=j₃.2.1;omega)
  have h₄:=exactEdge gu gz gv (by omega) (by omega) (by have :=j₄.2.1;omega)
  have h₅:=exactEdge gv gu right.2.1 (by omega) (by omega) (by have :=j₅.2.1;omega)
  refine splice ll rr ⟨gx,by omega⟩ ⟨gz,by omega⟩ ⟨gu,ku⟩ ⟨gv,by omega⟩
    h₁ h₂ h₃ h₄ h₅ (by simp;omega) ?_
  rw [cat,cat,turnFee]
  have a0 : fee r t [X',Y',Z',U',V']=fee r t [X,Y,Z,U,V] :=by
    simp [fee];omega
  omega

theorem blocked (h : Range r t) (left : flank r t A.a O.a xs C X)
    (right : flank r t B.a O'.a ys D V)
    (j₁ : Check r t C X Y) (j₂ : Check r t X Y Z) (j₃ : Check r t Y Z U)
    (j₄ : Check r t Z U V) (j₅ : Check r t U V D)
    (b : slim r t A O (xs++[X,Y,Z,U,V]++ys.reverse) O' B) :
    ¬Shift r t C X Y Z U V D i₁ i₂ k l m := by
  exact fun e=>b.2.2.2 (trade h left right j₁ j₂ j₃ j₄ j₅ e)
end E612.Beach
