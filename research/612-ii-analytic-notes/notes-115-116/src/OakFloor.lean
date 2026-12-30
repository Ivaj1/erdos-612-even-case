import OakWhole
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def raw (X Y : Pt) := X.u+X.a-Y.a
def widthA (r t : Int) (X Y : Pt) := t*(3*r-1)+X.u-X.a-Y.a
def leastQ (r t : Int) (X Y : Pt) :=
  max (raw X Y / 2+1) (num (widthA r t X Y * X.u) (2*r*X.u-X.a))

theorem leastQok (e : side r t X Y I) :
    1≤leastQ r t X Y ∧ raw X Y<2*leastQ r t X Y ∧
    widthA r t X Y * X.u+X.a*leastQ r t X Y≤2*r*leastQ r t X Y*X.u ∧
    2*leastQ r t X Y - raw X Y - t ≤ mass r t I := by
  obtain ⟨A,h,a,f,⟨Q,c,l,j,k,v⟩,s⟩:=e
  have g:=leCheck a c k
  have u:=pair j.rev g
  have p : 0<X.u:=a.1.2.2.1;have q : 0<Q.u:=j.1.2.2.1
  have m : Q.a=widthA r t X Y:=by have :=g.2.1;unfold widthA;omega
  have z : 0<widthA r t X Y * X.u :=Int.mul_pos (by rw [←m];exact j.1.1) p
  have w : widthA r t X Y * X.u ≤ Q.u*(2*r*X.u-X.a) := by rw [←m];grind
  have d : 1≤2*r*X.u-X.a := by
    by_cases i : 2*r*X.u-X.a≤0
    · have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤Q.u by omega) i;omega
    omega
  have j0:=ceil_spec z d
  have flow : num (widthA r t X Y * X.u) (2*r*X.u-X.a) ≤ Q.u := by
    by_cases i : Q.u≤num (widthA r t X Y * X.u) (2*r*X.u-X.a)-1
    · have :=Int.mul_le_mul_of_nonneg_right i (show 0≤2*r*X.u-X.a by omega)
      have :=j0.2.1;omega
    omega
  have n:=small g j (fun y=>f (below y c k))
  have y0 : raw X Y<2*Q.u:=n
  have low : leastQ r t X Y≤Q.u := by unfold leastQ;omega
  refine ⟨by have :=j0.1;unfold leastQ;omega,by unfold leastQ;omega,?_,?_⟩
  · have :=Int.mul_le_mul_of_nonneg_right
      (show num (widthA r t X Y * X.u) (2*r*X.u-X.a)≤leastQ r t X Y by unfold leastQ;omega)
      (show 0≤2*r*X.u-X.a by omega)
    have :=j0.2.2.1;grind
  have cro : X.a+Q.a+I.2.a=t*(3*r-1)+Q.u:=j.2.1
  have cgo : Q.a+X.a+Y.a=t*(3*r-1)+X.u:=g.2.1
  unfold mass size raw;omega

theorem bothLow (h : Quoin.Range r t) (ht : t≤r) (a : side r t X Y I)
    (b : side r t Y X J) (l : X.u+Y.u<2*t) :
    2*t<leastQ r t X Y+leastQ r t Y X := by
  obtain ⟨u,c,m,_⟩:=leastQok a;obtain ⟨v,d,i,_⟩:=leastQok b
  obtain ⟨_,_,x,_⟩:=a;obtain ⟨_,_,y,_⟩:=b
  unfold widthA at m i;unfold raw at c d
  rcases Int.le_total Y.u X.u with e|e
  · rw [show t*(3*r-1)+Y.u-Y.a-X.a=t*(3*r-1)+Y.u-X.a-Y.a by omega] at i
    exact extraMargin h.hr ht x.1.1 y.1.1 x.1.2.2.1 y.1.2.2.1 u v e (by omega) c (pair x y.rev) m i
  rw [show t*(3*r-1)+X.u-X.a-Y.a=t*(3*r-1)+X.u-Y.a-X.a by omega] at m
  have :=extraMargin h.hr ht y.1.1 x.1.1 y.1.2.2.1 x.1.2.2.1 v u e (by omega) d (pair y x.rev) i m
  omega
end E612.Oak
