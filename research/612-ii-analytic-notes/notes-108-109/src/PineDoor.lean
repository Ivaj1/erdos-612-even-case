import PineScan
import SlatePrice
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

variable {D : Box}
def door (x : Int) := 55+Slate.price 5 x
def rim (W : Cost) (D : Box) (x b : Int) :=
   ∃ A k, Slate.endOk A ∧ A.a=346-x ∧ can 12 D A Slate.H k ∧
    b=W A.a 5+k+115
def aligned (W : Cost) (D : Box) :=
   ∀ x, Slate.node x → rim W D x (door x) ∧ ∀ b, rim W D x b → b≤door x

theorem farSide (f : Best 12 D M) (u : aligned W D)
    (e : Slate.endOk Z) (g : Z.a=346-y) (p : Slate.node y) :
    W Z.a Slate.H.a+M Z Slate.H+115≤door y :=
  (u _ p).2 _ ⟨Z,_,e,g,f.mem _ _,rfl⟩

theorem pin (T : Rule 12 10 h W D) (z : 0≤h) (u : aligned W D) :
    Slate.bounded (Slate.price 5) := by
  obtain ⟨M,l⟩:=best z T
  rintro x y b ⟨n,p,q,X,Z,s,v,w,a,c,k,g,o⟩
  obtain ⟨A,j,d,m,h1,h2⟩:=(u _ p).1
  have wa:=l.top _ _ _ h1
  have h3:=farSide l u c w q
  obtain ⟨B,y1,y2⟩ : ∃ B, Slate.endOk B ∧ B.a=y := by
    have x0:=q.1;have x1:=q.2
    exact ⟨⟨y,y,1⟩,⟨by unfold Good;simp;omega,by change (1:Int)≤19;decide⟩,rfl⟩
  have e : Scan 12 10 A Slate.H (Slate.H::s) Z Slate.H :=
    ⟨rfl,X,Slate.crossing d a (by omega),k⟩
  have v1:=entry ⟨by decide,by decide⟩ T z l d.1 y1.1 e
    (Slate.crossing c y1 (by omega)) (by decide) (by decide)
  have v2 : fee 12 10 (Slate.H::s) = Slate.fee s-115 := by
    unfold fee Slate.fee
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,Slate.H]
    omega
  rw [v2,o] at v1
  simp only [Slate.H,door] at *
  omega

theorem phaseThree (T : Rule 12 10 h W D) (z : 0≤h) (u : aligned W D)
    {N : Nat} (g : Slate.hand x y b N) :
    Slate.twin 3 x+Slate.twin 3 y≤2*b := by
  have f:=pin T z u
  have :=f _ _ _ (Slate.asWay g)
  have :=f _ _ _ (Slate.asWay (Slate.revHand g))
  have e : Slate.twin 3 x = Slate.price 5 x-Slate.price 5 (Slate.reflect x)-Slate.toll x :=
    Slate.formula (t:=5) (by decide) (by decide) g.1
  have p : Slate.twin 3 y = Slate.price 5 y-Slate.price 5 (Slate.reflect y)-Slate.toll y :=
    Slate.formula (t:=5) (by decide) (by decide) g.2.1
  omega
end E612.Pine
