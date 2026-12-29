import PineClosed
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

def piece (c l R x p : Int) :=
  x≤c*p+R ∧ (x≤c*p ∨ x+l≤(c+1)*p)

theorem exactSide (g : Good r t X) (v : Good r t A) (w : 0≤R) (s : R≤slack A)
    (u : 1+X.a+A.a≤t*(3*r-1)+X.u) (z : 1+X.a+A.a≤t*(3*r-1)+A.u) :
    (Large.tax r A X≤R ∧ Large.tax r X A≤slack X) ↔
    piece (2*r-A.k) (left A) R X.a X.u := by
  have w0 : 0≤slack X := by unfold slack;have :=g.2.2.2.2.2.2;omega
  have e:=g.2.2.1
  have h:=g.2.2.2.2.2.1
  have h1:=g.2.2.2.2.2.2
  have p:=left_pos v
  have m : Face r t X A.a (slack X) :=
    ⟨g,⟨v.1,v.2.1⟩,u,w0,Int.le_refl _⟩
  have n : Face r t A X.a R:=⟨v,⟨g.1,g.2.1⟩,by omega,w,s⟩
  have low : X.a≤(2*r-A.k)*X.u ↔ X.k≤2*r-A.k := by
    constructor
    · intro i
      by_cases j : 2*r-A.k<X.k
      · have :=Int.mul_le_mul_of_nonneg_right (show 2*r-A.k≤X.k-1 by omega) (show 0≤X.u by omega)
        omega
      omega
    intro i
    have :=Int.mul_le_mul_of_nonneg_right i (show 0≤X.u by omega)
    omega
  constructor
  · intro a
    have b:=capSum n m a
    refine ⟨by have :=a.1;unfold Large.tax at this;omega,?_⟩
    by_cases f : X.k≤2*r-A.k
    · exact .inl (low.mpr f)
    have e : A.k+X.k=2*r+1 := by omega
    have :=((onEdge n m e).mp a).2
    unfold slack at this
    right;rw [show 2*r-A.k+1=X.k by omega];omega
  rintro ⟨a,b⟩
  have i : Large.tax r A X≤R := by unfold Large.tax;omega
  refine ⟨i,?_⟩
  by_cases o : X.k≤2*r-A.k
  · rw [Good.zero v (show X.k+A.k≤2*r by omega)]
    exact w0
  have l : X.a+left A≤(2*r-A.k+1)*X.u:=b.resolve_left (fun f=>o (low.mp f))
  have y : X.k=2*r-A.k+1 := by
    by_cases f : 2*r-A.k+1<X.k
    · have :=Int.mul_le_mul_of_nonneg_right (show 2*r-A.k+1≤X.k-1 by omega) (show 0≤X.u by omega)
      omega
    omega
  rw [←y] at l
  unfold Large.tax slack
  rw [show 2*r-X.k=A.k-1 by omega]
  unfold left at *;omega

theorem mono (c0 : 0≤c) (s : piece c l R x p) (g : p≤q) :
    piece c l R x q := by
  have :=Int.mul_le_mul_of_nonneg_left g c0
  have :=Int.mul_le_mul_of_nonneg_left g (show 0≤c+1 by omega)
  unfold piece at *;omega

def up (x c : Int) := -((-x)/c)

theorem round (u : 1≤c) : up x c≤p ↔ x≤c*p := by
  have v : -p≤(-x)/c ↔ -p*c≤ -x := Int.le_ediv_iff_mul_le (by omega)
  rw [Int.neg_mul,Int.mul_comm p c] at v
  unfold up;omega

def boundSide (c l R x : Int) :=
   max (up (x-R) c) (min (up x c) (up (x+l) (c+1)))

theorem boundary (e : 1≤c) : piece c l R x p ↔ boundSide c l R x≤p := by
  unfold piece boundSide
  have :=round (x:=x-R) (p:=p) e
  have :=round (x:=x) (p:=p) e
  have :=round (x:=x+l) (p:=p) (c:=c+1) (by omega)
  omega

theorem full (g : 1≤x) : piece 0 l R x p ↔ x≤R ∧ x+l≤p := by
  unfold piece;simp;omega

theorem jointly (ca : 0≤c) (h : 0≤s) (i : x≤c*p+s) (j : z≤c*q+s) :
    max 0 (x-c*p)+max 0 (z-c*q)≤s ↔ x+z≤c*(p+q)+s := by
  rw [Int.mul_add];omega

end E612.Pine
