import OakCredit
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)

inductive Path (r t : Int) : Node → Node → Int → Int → Prop where
| stay {I : Node} : safe r t I → Path r t I I 0 0
| more {I J K : Node} {b c q u : Int} : Path r t I J b u → swing r t J K c q →
    Path r t I K (b+c) (u+(q-t))

def reservoir (r t : Int) (I J : Node) (z d : Int) :=
  ∃ K M u v p q f, Path r t I K u p ∧ Path r t J M v q ∧ supply r t K M (2*f)
    ∧ z=u+v+f ∧ d=p+q

inductive Account (r t : Int) : Node → Node → Int → Int → Int → Prop where
| one {I J : Node} {z d : Int} : reservoir r t I J z d → Account r t I J z d 0
| more {I J K M : Node} {b c w d e f : Int} : Account r t I J b d f → need r t J K (2*c) →
    reservoir r t K M w e → Account r t I M (b-c+w) (d+e) (f+1)

theorem liftPath (g : Trail r t I J b) : ∃ z d, b=2*z ∧ Path r t I J z d := by
  induction g with
  | stay h => exact ⟨0,0,rfl,.stay h⟩
  | next _ e ih =>
    obtain ⟨z,d,k,u⟩:=ih
    obtain ⟨v,q,w,j⟩:=witness e
    exact ⟨z+v,d+(q-t),by omega,.more u j⟩

theorem liftPool (a : pool r t I J z) : ∃ d, reservoir r t I J z d := by
  obtain ⟨K,M,u,v,f,j,k,p,w⟩:=a
  obtain ⟨b,c,e,g⟩:=liftPath j
  obtain ⟨b',c',e',g'⟩:=liftPath k
  exact ⟨_,K,M,b,b',c,c',f,g,g',p,by omega,rfl⟩

theorem liftSeries (a : Series r t I J z) : ∃ d f, Account r t I J z d f := by
  induction a with
  | one g =>
    obtain ⟨d,p⟩:=liftPool g;exact ⟨_,_,.one p⟩
  | next _ n g ih =>
    obtain ⟨d,f,p⟩:=ih;obtain ⟨e,v⟩:=liftPool g
    exact ⟨_,_,.more p n v⟩

theorem telescopes (a : Path r t I J b d) : b+mass r t J=mass r t I+2*d := by
  induction a with
  | stay h => omega
  | more _ j ih => have :=drift j;omega

theorem value (a : reservoir r t I J z d) :
    z=mass r t I+mass r t J+2*d := by
  obtain ⟨K,M,u,v,p,q,f,x,y,w,a,k⟩:=a
  have :=telescopes x;have :=telescopes y;have :=spent w.2.2;omega

theorem total (h : Range r t) (ht : t≤r) (a : Account r t I J z d b) :
    mass r t I+mass r t J+2*(d+b)≤z := by
  induction a with
  | one v => have :=value v;omega
  | more _ n j ih => have :=gain h ht n;have :=value j;omega

theorem obstruction (h : Range r t) (ht : t≤r) (a : Counter r t) :
    ∃ I J z d b, Account r t I J z d b ∧ z<0 ∧
      mass r t I+mass r t J+2*(d+b)≤z ∧ d+b≤t-2 := by
  have e : ∃ I J z, Series r t I J z ∧ z<0 := by
    by_cases g : ∃ I J z, Series r t I J z ∧ z<0
    · exact g
    exact False.elim ((exactSeries h ht).2
      (fun I J z s=>Int.le_of_not_gt (fun k=>g ⟨I,J,z,s,k⟩)) a)
  obtain ⟨I,J,z,k,u⟩:=e
  obtain ⟨d,b,w⟩:=liftSeries k
  have v:=total h ht w;have :=lower (anchors k).1;have :=lower (anchors k).2
  exact ⟨_,_,_,_,_,w,u,v,by omega⟩
end E612.Oak
