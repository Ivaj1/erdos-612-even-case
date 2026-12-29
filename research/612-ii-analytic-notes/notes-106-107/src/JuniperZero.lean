import JuniperFinal
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold}

theorem first (T : Half r t 0 W N) (f : Triple r t a X b) (l : X.k≤r) :
    W a X.a-W X.a b≤X.a-t*r := by
  have v:=f.good.2.2.2.2.2.2
  have :=T.low _ _ _ 0 f l (Int.le_refl _) (Int.le_refl _) (by simp [useL,slack];omega)
  unfold gain at *;omega

theorem both (T : Half r t 0 W N) (f : Triple r t a X Y.a) (g : Triple r t X.a Y b)
    (l : X.k≤r) (m : Y.k<2*r) (u : Birch.Edge r X Y) :
    W a X.a-W Y.a b≤X.a+Y.a-2*(t*r) := by
  by_cases e : Y.k≤r
  · have :=first T f l;have :=first T g e;omega
  have v:=u.fst;have w:=u.snd;unfold Birch.alone at *
  have j:=T.pair a X Y b 0 f g l (by omega) (Int.le_refl _) (Int.le_refl _)
    (by simp [useL,slack];omega) (by unfold rest slack;omega) (by omega)
  dsimp only [gain] at j
  omega

theorem equalEdge (u : Good r t X) (v : Good r t Y) (e : X.u=Y.u)
    (k : X.a+Y.a≤2*r*X.u) : Birch.Edge r X Y := by
  have x:=u.2.2.2.2.2;have y:=v.2.2.2.2.2
  have d:=u.2.2.1
  have p : X.k+Y.k≤2*r+1 := by
    by_cases l : 2*r+2≤X.k+Y.k
    · have :=Int.mul_le_mul_of_nonneg_right l (show 0≤X.u by omega)
      rw [Int.add_mul,Int.add_mul,Int.two_mul X.u] at this
      rw [Int.sub_mul,Int.one_mul] at x
      rw [←e,Int.sub_mul,Int.one_mul] at y;omega
    omega
  refine ⟨p,?_,?_⟩
  · have s : X.a+Y.a-(2*r-X.k)*Y.u≤X.k*X.u := by rw [←e,Int.sub_mul];omega
    unfold Birch.alone Large.tax;omega
  have s : X.a+Y.a-(2*r-Y.k)*X.u≤Y.k*Y.u := by rw [←e,Int.sub_mul];omega
  unfold Birch.alone Large.tax;omega

def point (r t x : Int) (W : Cost) := W (t*(3*r-1)-x) 1

theorem unit (H : Range r t) (T : Half r t 0 W N)
    (v : q≤x) (g : x≤t*(3*r-1)-1) (l : 1≤q)
    (e : x≤(2*r-1)*q) (p : t*(3*r-1)+q-1-x≤(2*r-1)*q)
    (z : t*(3*r-1)+q-1-x≤r*q ∨ t*(3*r-1)+q-1≤2*r*q) :
    point r t x W-point r t (x-(q-1)) W≤q-t := by
  let y:=t*(3*r-1)+q-1-x
  have a:=degree H;have m:=H.hr
  have u : width r t x:=by unfold width;omega
  have b : width r t y:=by unfold width y;omega
  have c : width r t 1:=by unfold width;omega
  let X : Pt:=⟨x,q,num x q⟩
  let Y : Pt:=⟨y,q,num y q⟩
  obtain ⟨x0,x1⟩:=seat H u l e
  obtain ⟨y0,y1⟩:=seat H b l p
  have A0:=one H c (Int.le_refl _)
  have w : Triple r t (t*(3*r-1)-x) (fill 1 1) X.a :=
    ⟨A0.1,by unfold width;omega,u,by simp only [X,fill];omega⟩
  have f : Triple r t 1 X Y.a:=⟨x0,c,b,by simp only [X,Y,y];omega⟩
  have h : Triple r t X.a Y 1:=⟨y0,u,c,by simp only [X,Y,y];omega⟩
  have d : t*(3*r-1)-(x-(q-1))=y := by unfold y;omega
  have deg : t*(3*r-1)=3*(t*r)-t := by grind
  unfold point;rw [d]
  have o : x+y=t*(3*r-1)+q-1 := by unfold y;omega
  by_cases b0 : y≤r*q
  · have j : Birch.Edge r (fill 1 1) X := by
      have p1 : 1+X.k≤2*r := by change X.k<2*r at x1;omega
      refine ⟨by change 1+X.k≤2*r+1;omega,?_,?_⟩
      · unfold Birch.alone;rw [Good.zero x0 p1];simp [fill]
      unfold Birch.alone
      rw [Good.zero A0.1 (by change X.k+1≤2*r;omega)]
      have w1 : X.a≤X.k*X.u:=x0.2.2.2.2.2.2;omega
    have g1:=both T w f A0.2 x1 j
    have g2:=first T h (oneMore H b l b0).2
    change W _ 1-W x y≤1+x-2*(t*r) at g1
    change W x y-W y 1≤y-t*r at g2
    omega
  have j : Birch.Edge r X Y:= equalEdge x0 y0 rfl (by change x+y≤2*r*q;unfold y at *;omega)
  have k : x≤r*q := by
    have m : x+y≤2*r*q := by unfold y at *;omega
    rw [Int.mul_assoc] at m;omega
  have g1:=first T w A0.2
  have g2:=both T f h (oneMore H u l k).2 y1 j
  change W _ 1-W 1 x≤1-t*r at g1
  change W 1 x-W y 1≤x+y-2*(t*r) at g2
  omega

theorem closing (H : Range r t) (T : Half r t 0 W N) :
    point r t 1 W-point r t (t*(3*r-1)-1) W≤1-t*r := by
  have :=degree H
  have a:=one H (show width r t 1 by unfold width;omega) (Int.le_refl _)
  have g : Triple r t (t*(3*r-1)-1) (fill 1 1) 1 :=
    ⟨a.1,by unfold width;omega,by unfold width;omega,by simp [fill] <;> omega⟩
  have :=first T g a.2;unfold point
  rw [show t*(3*r-1)-(t*(3*r-1)-1)=1 by omega];exact this

end E612.Juniper
