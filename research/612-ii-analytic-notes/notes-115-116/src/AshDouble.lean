import AshTwo
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (fee cat)
def toll (r t : Int) (A : Pt) (xs : List Pt) (B : Pt) :=
  A.a+B.a-2*(t*r)+2*fee r t xs

theorem back (g : Scan r t A X xs Y B) :
    Scan r t B Y xs.reverse X A := by
  induction xs generalizing A X with
  | nil =>
    rw [Scan] at g
    exact ⟨g.2.symm,g.1.symm⟩
  | cons a l ih =>
    rw [Scan] at g
    obtain ⟨rfl,U,e,k⟩:=g
    rw [List.reverse_cons]
    exact (ih k).cat (ys:=[X]) ⟨rfl,A,e.rev,rfl,rfl⟩

theorem feeBack (r t : Int) (xs : List Pt) : fee r t xs.reverse=fee r t xs := by
  simp [fee,List.map_reverse,List.sum_reverse]

theorem update (g : Scan r t A X xs Y B) (e : xs≠[])
    (c : V.a=A.a) (p : Large.tax r X V≤Large.tax r X A) :
    Scan r t V X xs Y B := by
  cases xs with
  | nil => contradiction
  | cons =>
    rw [Scan] at g
    obtain ⟨a,U,h,l⟩:=g
    refine ⟨a,U,⟨h.1,?_,?_⟩,l⟩
    · rw [c];exact h.2.1
    have :=h.2.2;omega

theorem double (g : Scan r t A X xs Y B) (e : xs≠[])
    (a : fits r t A X) (b : fits r t B Y) :
    ∃ P Q zs, zs≠[] ∧ Scan r t P Q zs P Q ∧ fee r t zs=toll r t A xs B ∧
      zs.length=2*(xs.length+1) := by
  obtain ⟨V,c,q,p⟩:=a
  obtain ⟨U,d,u,l⟩:=b
  have j:=back (update (back (update g e c p)) (by simpa using e) d l)
  rw [List.reverse_reverse] at j
  have left : Scan r t X V [V] V X := ⟨rfl,X,q,rfl,rfl⟩
  have right : Scan r t Y U [U] U Y := ⟨rfl,Y,u,rfl,rfl⟩
  refine ⟨X,V,_,by simp,((left.cat j).cat right).cat (back j),?_,?_⟩
  · rw [cat,cat,cat,feeBack]
    have e1 : fee r t [V]=A.a-t*r:=by simp [fee,c]
    have e2 : fee r t [U]=B.a-t*r:=by simp [fee,d]
    rw [e1,e2];unfold toll;omega
  simp;omega

def clean (r t : Int) (xs : List Pt) := ∃ A X, xs≠[] ∧ Scan r t A X xs A X

theorem reflect (g : Scan r t A X xs Y B) (e : xs≠[])
    (a : fits r t A X) (b : fits r t B Y)
    (l : toll r t A xs B<0) : Counter r t := by
  obtain ⟨P,Q,zs,x,v,c,_⟩:=double g e a b
  exact Failure.counter ⟨P,Q,zs,x,v,by unfold fee at c;omega⟩
end E612.Ash
