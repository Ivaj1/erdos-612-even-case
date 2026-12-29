import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def node (x : Int) := 160≤x ∧ x≤173
def H : Pt := ⟨5,1,5⟩
def fee (ys : List Pt) := (ys.map Pt.a).sum-120*(ys.length:Int)
def endOk (X : Pt) := Good 12 10 X ∧ X.k≤19

def road (x y b : Int) (n : Nat) := node x ∧ node y ∧
  ∃ (X Z : Pt) (s : List Pt), X.a=x ∧ Z.a=346-y ∧ endOk X ∧ endOk Z ∧
    Scan 12 10 H X s Z H ∧ s.length=n ∧ fee s-115=b

def way (x y b : Int) := ∃ n, road x y b n

theorem crossing (a : endOk Z) (e : endOk X) (f : Z.a+X.a=346) : Check 12 10 Z H X := by
  apply exactEdge (by unfold Good;simp [H]) a.1 e.1
  · have :=a.2;simp only [H];omega
  · have :=e.2;simp only [H];omega
  · simp only [H];omega

theorem roadPos (p : road x y b n) : 0<n := by
  obtain ⟨a,t,X,Z,s,_,_,_,_,h,rfl,_⟩:=p
  cases s with
  | nil => simp only [Scan] at h;unfold node at *;obtain ⟨rfl,rfl⟩:=h;simp only [H] at *;omega
  | cons => simp

theorem crossSum (s t : List Pt) : fee (s++(H::t))=fee s-115+fee t := by
  simp [fee,H];omega

theorem addRoad (p : road x y b n) (q : road y z c k) : road x z (b+c) (n+(k+1)) := by
  have hp:=roadPos p
  have hq:=roadPos q
  obtain ⟨a,_,X,A,s,eq1,eq2,P,U,h,rfl,rfl⟩:=p
  obtain ⟨_,d,B,Z,t,eq3,eq4,V,Q,g,rfl,rfl⟩:=q
  have e : Scan 12 10 A H (H::t) Z H := ⟨rfl,B,crossing U V (by omega),g⟩
  exact ⟨a,d,X,Z,_,eq1,eq4,P,Q,h.cat e,by simp,by rw [crossSum];omega⟩

theorem addWay (p : way x y b) (q : way y z c) : way x z (b+c) := by
  obtain ⟨_,p⟩:=p;obtain ⟨_,q⟩:=q;exact ⟨_,addRoad p q⟩

theorem noLoop (p : ¬Counter 12 10) (q : way x x b) : 0≤b := by
  obtain ⟨_,a,d,X,Z,s,eq1,eq2,P,Q,h,rfl,rfl⟩:=q
  apply Int.le_of_not_gt; intro m
  have u : Scan 12 10 Z H (H::s) Z H := ⟨rfl,X,crossing Q P (by omega),h⟩
  apply p;apply Failure.counter
  exact ⟨_,_,_,by simp,u,by unfold fee at m;simp [H];omega⟩
end E612.Slate
