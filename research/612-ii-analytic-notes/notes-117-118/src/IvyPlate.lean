import IvyCorner
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem bandPair (k : Band r t Q M)
    (e : Check r t A X Y) (f : Check r t X Y B)
    (a : 1≤A.a) (b : 1≤B.a) (u : A.a≤M) (v : B.a≤M) :
    Pair (2*r-1) Q X.a Y.a (M-A.a) (M-B.a) X.u Y.u := by
  have x:=e.2.1;have y:=f.2.1;have i:=k.ident;have j:=k.bound
  exact ⟨by have :=k.hr;omega,by have :=k.big;omega,e.1.1,f.1.1,
     e.1.2.2.1,f.1.2.2.1,by omega,by omega,by omega,by omega,by omega,by omega,
     by rw [show 2*r-1+1=2*r by omega];exact Ash.pair e f⟩

theorem edgeCost (k : Band r t Q M)
    (e : edge r t I J b) (u : low M I) (v : low M J) :
    2*(cost r t Q M c I + cost r t Q M c J) ≤ b := by
  obtain ⟨⟨a,b',x,y⟩,rfl⟩:=e
  have g:=x.2.1;have l:=y.2.1
  have :=passage (c:=c) k (bandPair k x y a.1 b'.1 u v)
    (z:=t*(3*r-1)+1-J.1.a-J.2.a) (by omega)
  have :=passage (c:=c) k (bandPair k y.rev x.rev b'.1 a.1 v u)
    (z:=t*(3*r-1)+1-I.1.a-I.2.a) (by omega)
  unfold cost;omega

theorem sameEnd (e : off r t I J) : I.1.a=J.1.a := by
  obtain ⟨Q,a,b,_⟩:=e.2.1;omega

theorem stepCost (k : Band r t Q M)
    (e : step r t I J b) (u : low M I) (v : low M J) :
    2*(cost r t Q M c I - cost r t Q M c J) ≤ b := by
  obtain ⟨_,K,g,l⟩:=e
  have w : low M K :=by unfold low at *;rw [sameEnd l];exact v
  have :=edgeCost (c:=c) k g u w;have :=hinge (c:=c) k l.2.1 w
  omega

theorem needCost (k : Band r t Q M)
    (e : need r t I J b) (u : low M I) (v : low M J) :
    b ≤ 2*(cost r t Q M c I + cost r t Q M c J) := by
  obtain ⟨_,K,N,g,l,j⟩:=e
  have w : low M K :=by unfold low at *;rw [sameEnd l];exact u
  have a : low M N :=by unfold low at *;rw [sameEnd j];exact v
  have :=edgeCost (c:=c) k g w a
  have :=hinge (c:=c) k l.2.1 w
  have :=hinge (c:=c) k j.2.1 a
  omega
end E612.Ivy
