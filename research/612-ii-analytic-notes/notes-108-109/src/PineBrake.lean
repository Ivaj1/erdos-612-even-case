import PineDoor
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

variable {D D' D'' : Box}

def leastEnd (r t : Int) (X : Pt) (y : Int) :=
  max 1 (t*(3*r-1)+up y (2*r+1-X.k)-X.a-y)

theorem angle (g : Pair r t a X Y b) :
    width r t (leastEnd r t X Y.a) ∧ leastEnd r t X Y.a≤b := by
  have x:=g.fst.good;have y:=g.snd.good
  have c : Face r t X Y.a (slack X) :=
    ⟨x,⟨y.1,y.2.1⟩,by have :=g.fst.lw.1;have :=g.fst.rule;omega,
      by unfold slack;have :=x.2.2.2.2.2.2;omega,Int.le_refl _⟩
  have d : Face r t Y X.a (slack Y) :=
    ⟨y,⟨x.1,x.2.1⟩,by have :=g.snd.rw.1;have :=g.snd.rule;omega,
      by unfold slack;have :=y.2.2.2.2.2.2;omega,Int.le_refl _⟩
  have v:=capSum c d ⟨g.one,by have :=g.two;unfold rest at this;omega⟩
  have i:=x.2.2.2.2.1;have p:=y.2.2.1;have u:=y.2.2.2.2.2.2
  have :=Int.mul_le_mul_of_nonneg_right (show Y.k≤2*r+1-X.k by omega) (show 0≤Y.u by omega)
  have :=(round (x:=Y.a) (p:=Y.u) (c:=2*r+1-X.k) (by omega)).mpr (by omega)
  have :=g.snd.rule;have :=g.snd.rw
  unfold width leastEnd at *;omega

def brake (r t : Int) (W : Cost) (D : Box) :=
  ∀ A x R k, D A x R k → ∀ X y, X.a=x → Triple r t A.a X y → X.k≤r →
    Large.tax r A X≤R → Large.tax r X A≤slack X →
    k+W A.a x+2*(t*r)≤x+y+W y (leastEnd r t X y)

theorem parked (s : east r t W) (v : brake r t W D) :
    ∀ A x R k, ¬send r t W D A x R k := by
  rintro Y b R k ⟨A,X,i,j,m,g,p,q,_,rfl,h⟩
  have l : 0≤Large.tax r X Y:=by unfold Large.tax;omega
  have w:=v _ _ _ _ m X _ rfl g.fst g.low p (by omega)
  have :=s _ _ _ _ g.snd.lw g.fst.rw (angle g).1 g.snd.rw (angle g).2
  unfold rise at h;omega

theorem three (H : Range r t) (z : 0≤h) (base : fence r t W) (one : Low r t W)
    (s : east r t W) (a : includes (issue r t W) D)
    (b : includes (send r t W D) D') (c : includes (send r t W D') D'')
    (p : accept r t h W D) (q : accept r t h W D') (w : accept r t h W D'')
    (u : brake r t W D'') : ¬Counter r t := by
  let V : Box:=fun A x R j=>D A x R j ∨ D' A x R j ∨ D'' A x R j
  have g : accept r t h W V := by
    rintro A x R j (k|k|k)
    · exact p _ _ _ _ k
    · exact q _ _ _ _ k
    exact w _ _ _ _ k
  apply closed H (W:=W) (D:=V) _ z
  refine ⟨base,?_,one,?_,?_,?_⟩
  · intro A x R j k
    have v:=g _ _ _ _ k
    exact ⟨v.1,v.2.1,v.2.2.1⟩
  · intro x X Y y l t1
    obtain ⟨i,j,f,f1,f2⟩:=a Y y _ _ ⟨x,X,l,rfl,rfl,t1⟩
    exact ⟨i,j,Or.inl f,f1,f2⟩
  · intro A x R j k
    exact (g _ _ _ _ k).2.2.2
  rintro A x R j f X Y y rfl g1 l n v
  rcases f with k|k|k
  · obtain ⟨i',j',f0,y1,y2⟩:=b Y y _ _ ⟨A,X,R,j,k,g1,l,n,rfl,rfl,v⟩
    exact ⟨i',j',Or.inr (Or.inl f0),y1,y2⟩
  · obtain ⟨i',j',f0,y1,y2⟩:=c Y y _ _ ⟨A,X,R,j,k,g1,l,n,rfl,rfl,v⟩
    exact ⟨i',j',Or.inr (Or.inr f0),y1,y2⟩
  exact False.elim (parked s u Y y _ _ ⟨A,X,R,j,k,g1,l,n,rfl,rfl,v⟩)
end E612.Pine
