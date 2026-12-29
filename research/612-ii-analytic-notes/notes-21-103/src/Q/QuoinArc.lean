import LargePort
import LargeCounter
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
abbrev Cost := Int → Int → Int
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

def fee (r t : Int) (xs : List Pt) := (xs.map Pt.a).sum-t*r*(xs.length:Int)
theorem cat (r t : Int) (xs ys : List Pt) : fee r t (xs++ys)=fee r t xs+fee r t ys := by
  simp [fee,Int.mul_add];omega

def side (r t : Int) (X : Pt) := Good r t X ∧ X.k≤r
def width (r t L : Int) := 1≤L ∧ L≤2*(t*(3*r-1))
def arc (r t L x z R b : Int) :=
  width r t L ∧ width r t R ∧
  ∃ (A X Z B : Pt) (s : List Pt), A.a=L ∧ X.a=x ∧ Z.a=z ∧ B.a=R ∧
    side r t X ∧ side r t Z ∧ s≠[] ∧ Scan r t A X s Z B ∧ fee r t s=b

def fits (r t : Int) (F : Cost) :=
  ∀ L x z R b, arc r t L x z R b → F L x-F z R≤b

def improves (r t : Int) (A B X : Pt) :=
  A.a=B.a ∧ (A.u≤B.u ∨ (X.k≤r ∧ side r t B))
theorem modify (h : improves r t A B X) (f : Check r t A X C) : Check r t B X C := by
  have g : Large.tax r X B≤Large.tax r X A := by
    obtain ⟨v,u|⟨a,b⟩⟩:=h
    · have k:=f.1.2.2.2.2.1
      have :=Int.mul_le_mul_of_nonneg_left u (show 0≤2*r-X.k by omega)
      unfold Large.tax;omega
    · rw [Good.zero b.1 (by have :=b.2;omega)];unfold Large.tax;omega
  exact ⟨f.1,by have :=f.2.1;have :=h.1;omega,by have :=f.2.2;omega⟩
theorem reLeft (h : improves r t A B X) (g : Scan r t A X xs Z V) (a : xs≠[]) :
    Scan r t B X xs Z V := by
  cases xs with
  | nil => contradiction
  | cons =>
    rw [Scan] at g
    obtain ⟨f,K,q,u⟩:=g
    exact ⟨f,K,modify h q,u⟩
theorem reRight (h : improves r t A B Z) (g : Scan r t U X xs Z A) (a : xs≠[]) :
    Scan r t U X xs Z B := by
  induction xs generalizing U X with
  | nil => contradiction
  | cons K xs ih =>
    rw [Scan] at g
    obtain ⟨rfl,Y,f,u⟩:=g
    by_cases q : xs=[]
    · subst xs;rw [Scan] at u;obtain ⟨rfl,rfl⟩:=u
      exact ⟨rfl,B,(modify h f.rev).rev,rfl,rfl⟩
    exact ⟨rfl,Y,f,ih u q⟩

theorem append (a : arc r t L x z R b) (g : arc r t z R f y c) :
    arc r t L x f y (b+c) := by
  obtain ⟨a1,_,A,X,Z,B,s,a0,x0,z0,b0,v,w,k,h,e⟩:=a
  obtain ⟨_,a2,C,U,V,Y,l,c0,u0,v0,y0,j,m,n,p,t0⟩:=g
  have p1:=reRight (B:=U) ⟨b0.trans u0.symm,.inr ⟨w.2,j⟩⟩ h k
  have p2:=reLeft (B:=Z) ⟨c0.trans z0.symm,.inr ⟨j.2,w⟩⟩ p n
  exact ⟨a1,a2,A,X,V,Y,s++l,a0,x0,v0,y0,v,m,by simp [k],p1.cat p2,by rw [cat,e,t0]⟩

theorem noClosed (p : ¬Counter r t) (g : Scan r t A X xs A X) (k : xs≠[]) :
    0≤fee r t xs := by
  by_cases a : (xs.map Pt.a).sum<t*r*(xs.length:Int)
  · exact False.elim (p (Failure.counter ⟨_,_,_,k,g,a⟩))
  unfold fee;omega
end E612.Quoin
