import QuoinLine
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

def liftPt (r t : Int) (A X : Pt) := fill A.a (t*(3*r-1)+A.a+X.a)
def wall (r t : Int) (A : Pt) : Pt :=
  ⟨2*(t*(3*r-1)),t*(3*r-1)+1+A.a,num (2*(t*(3*r-1))) (t*(3*r-1)+1+A.a)⟩
def tiny := fill 1 1
def door (r t : Int) := fill 1 (t*(3*r-1)+2)
theorem enlarge (e : Good r t C) (g : Check r t C A X) :
    improves r t A (liftPt r t A X) Y := by
  refine ⟨rfl,.inl ?_⟩
  have :=e.2.1;have :=g.2.1
  simp only [liftPt,fill];omega

theorem gates (h : Range r t) (a : Good r t A) (d : Good r t X) :
    side r t (door r t) ∧ Check r t tiny (door r t) (wall r t A) ∧
    Check r t (door r t) (wall r t A) (liftPt r t A X) ∧
    Check r t (wall r t A) (liftPt r t A X) X := by
  have l:=degree h;have j:=h.hr
  have v:=a.1;have w:=d.1;have b0:=d.2.2.1
  have k : side r t (liftPt r t A X) :=one h ⟨v,a.2.1⟩ (by omega)
  have f : side r t (door r t) :=one h ⟨by decide,by omega⟩ (by omega)
  have u : side r t tiny :=one h ⟨by decide,by omega⟩ (by decide)
  have m : (t*(3*r-1)+1+A.a)*2≤(2*r-1)*(t*(3*r-1)+1+A.a) := by
    have :=Int.mul_le_mul_of_nonneg_right (show 2≤2*r-1 by omega)
      (show 0≤t*(3*r-1)+1+A.a by omega);grind
  obtain ⟨g,b⟩:=seat h (show width r t (2*(t*(3*r-1))) from ⟨by omega,by omega⟩)
    (show 1≤t*(3*r-1)+1+A.a by omega) (by omega)
  change Good r t (wall r t A) at g
  change (wall r t A).k<2*r at b
  have i0:=exactEdge f.1 u.1 g (by simp only [tiny,door,fill];omega)
    (by simp only [door,fill];omega) (by simp only [door,tiny,fill,wall];omega)
  have i1:=exactEdge g f.1 k.1 (by simp only [door,fill];omega) (by simp only [liftPt,fill];omega)
    (by simp only [door,wall,liftPt,fill];omega)
  refine ⟨f,i0,i1,k.1,by simp only [wall,liftPt,fill];omega,?_⟩
  rw [Good.zero g (by simp only [liftPt,fill];omega)]
  unfold Large.tax
  simp only [liftPt,fill,Int.one_mul]
  have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤X.u by omega)
  omega
end E612.Quoin
