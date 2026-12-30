import OakMargin
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def mass (r t : Int) (I : Node) := size r t I-t

theorem lower (h : safe r t I) : 1-t≤mass r t I := by
  obtain ⟨P,c,g,_⟩:=h.2
  have :=g.1.2.2.1; have :=g.2.1;unfold mass size;omega

theorem spent (a : edge r t I J (2*b)) :
    mass r t I+mass r t J=b := by
  have :=a.1.2.2.1.2.1
  have :=a.1.2.2.2.2.1
  have :=a.2
  unfold mass size;omega

theorem gain (h : Quoin.Range r t) (ht : t≤r) (n : need r t I J (2*b)) :
    b+2≤mass r t I+mass r t J := by
  obtain ⟨p,K,M,⟨⟨_,_,a,d⟩,g⟩,⟨f,⟨Q,u,v,y,j,_⟩,_⟩,⟨l,⟨P,i,k,m,w,_⟩,_⟩⟩:=n
  have notQ : ¬fits r t Q K.2:=fun z=>f (below z u j)
  have notP : ¬fits r t P M.2:=fun z=>l (below z i w)
  have z:=stronger h.hr ht (leCheck a u j) (leCheck d.rev i w).rev y m (by omega) notQ notP
  have :=a.2.1;have :=d.2.1;have :=y.2.1;have :=m.2.1
  unfold mass size;omega

def swing (r t : Int) (I J : Node) (b q : Int) :=
    safe r t I ∧ ∃ (K : Node) (Q : Pt), edge r t I K (2*b) ∧ off r t K J ∧
      Q.a=K.1.a ∧ Q.a=J.1.a ∧ Check r t K.2 Q J.2 ∧
      Large.tax r K.2 Q≤Large.tax r K.2 K.1 ∧ Large.tax r J.2 Q≤Large.tax r J.2 J.1 ∧ Q.u=q

theorem witness (e : step r t I J b) : ∃ v q, b=2*v ∧ swing r t I J v q := by
  obtain ⟨u,K,⟨e,rfl⟩,g⟩:=e
  obtain ⟨Q,a,c,z,k,w⟩:=g.2.1
  exact ⟨_,Q.u,rfl,u,K,Q,⟨e,rfl⟩,g,a,c,z,k,w,rfl⟩

theorem drift (e : swing r t I J b q) :
    b+mass r t J=mass r t I+2*(q-t) := by
  obtain ⟨_,K,Q,j,_,c,d,g,_,_,rfl⟩:=e
  have :=spent j;have :=g.2.1
  unfold mass size at *;omega
end E612.Oak
