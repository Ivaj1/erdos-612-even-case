import QuoinTest
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

def left (X : Pt) := X.a-(X.k-1)*X.u
def slack (X : Pt) := X.k*X.u-X.a

def base (x k : Int) := if k≤1 then x else (x-1)%(k-1)+1

structure Face (r t : Int) (X : Pt) (y i : Int) : Prop where
  good : Good r t X
  other : width r t y
  outer : 1+X.a+y≤t*(3*r-1)+X.u
  pos : 0≤i
  cap : i≤slack X

theorem left_pos (g : Good r t X) : 1≤left X := by
  have :=g.2.2.2.2.2.1;unfold left;omega

theorem left_add (X : Pt) : left X+slack X=X.u := by unfold left slack;grind

theorem debris (g : Good r t X) :
    1≤base X.a X.k ∧ base X.a X.k≤left X ∧ left X≤X.a ∧
    (base X.a X.k<left X → X.k≤left X) := by
  have h:=left_pos g;have p:=g.2.2.1;have j:=g.2.2.2.1
  have a : left X≤X.a := by
    have := Int.mul_nonneg (show 0≤X.k-1 by omega) (show 0≤X.u by omega)
    unfold left;omega
  unfold base
  by_cases s : X.k≤1
  · simp only [ite_eq_left s]
    have e : left X=X.a := by unfold left;rw [show X.k=1 by omega];simp
    omega
  rw [ite_eq_right s]
  have l : 0<X.k-1:=by omega
  have c : (X.a-1)%(X.k-1)=(left X-1)%(X.k-1) := by
    conv => lhs;rw [show X.a-1=left X-1+X.u*(X.k-1) by unfold left;grind]
    simp
  rw [c]
  have u :=Int.emod_nonneg (left X-1) (show X.k-1≠0 by omega)
  have f :=Int.emod_lt_of_pos (left X-1) l
  by_cases b : left X-1<X.k-1
  · rw [Int.emod_eq_of_lt (by omega) b]
    omega
  refine ⟨by omega,by omega,a,?_⟩
  intro w
  by_cases b : left X-1<X.k-1
  · rw [Int.emod_eq_of_lt (by omega) b] at w
    omega
  omega

def accepts (r : Int) (X Y : Pt) (i j : Int) :=
  Large.tax r X Y≤i ∧ Large.tax r Y X≤j

theorem capOne (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (f : 2*r+2≤X.k+Y.k) (a : Large.tax r X Y≤i) : Y.u<X.u := by
  have b:=left_pos h.good
  have d:=left_pos g.good
  have p:=g.good.2.2.1
  have l:=h.cap;have z:=left_add X
  have :=Int.mul_nonneg (show 0≤X.k+Y.k-2*r-2 by omega) (show 0≤Y.u by omega)
  have e : Y.a-(2*r-X.k)*Y.u≤i := by unfold Large.tax at a;omega
  unfold left at d;grind

theorem capSum (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (a : accepts r X Y i j) : X.k+Y.k≤2*r+1 := by
  by_cases f : 2*r+2≤X.k+Y.k
  · have :=capOne h g f a.1
    have :=capOne g h (by omega) a.2
    omega
  omega

theorem onEdge (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (f : X.k+Y.k=2*r+1) :
    accepts r X Y i j ↔ left Y≤i ∧ left X≤j := by
  have :=left_pos h.good;have :=left_pos g.good
  unfold accepts Large.tax
  rw [show 2*r-X.k=Y.k-1 by omega,show 2*r-Y.k=X.k-1 by omega]
  unfold left at *;omega

end E612.Cedar
