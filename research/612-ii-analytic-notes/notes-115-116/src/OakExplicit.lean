import OakFloor
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {P Q : Face}

def allocation (r t : Int) : Ticket
| none => 0
| some (X,Y) => min (2*t-X.u-Y.u) (max 0 (2*leastQ r t X Y-raw X Y-t-1))
def part (r t : Int) := bill t (allocation r t)

theorem allocated (h : Range r t) (ht : t≤r) (e : port r t P I) :
    0≤part r t P ∧ part r t P + part r t (rev P) = 2*loss t P ∧
    (0<part r t P → part r t P+2≤2*mass r t I) := by
  cases P with
  | none => simp [part,bill,allocation,rev,loss]
  | some v =>
    obtain ⟨X,Y⟩:=v
    rw [port] at e
    obtain ⟨z,a,J,b⟩:=e
    have u:=bothLow h ht a b z
    have d:=(leastQok a).2.2.2
    have k : raw X Y + raw Y X=X.u+Y.u:=by unfold raw;omega
    simp only [part,bill,allocation,rev,loss]
    omega

theorem mixedBound (h : Range r t) (ht : t≤r)
    (u : port r t P I) (v : port r t Q J) (f : reservoir r t I J z d)
    (x : 0<part r t P) (y : 0<part r t Q) (k : -1≤d) :
    part r t P+part r t Q≤2*z := by
  have :=(allocated h ht u).2.2 x
  have :=(allocated h ht v).2.2 y
  have :=value f;omega

theorem oneBound (h : Range r t) (ht : t≤r)
    (u : port r t P I) (v : port r t Q J) (f : reservoir r t I J z d)
    (x : 0<part r t P) (y : part r t Q=0) (k : t-2≤2*d) :
    part r t P+part r t Q≤2*z := by
  have :=(allocated h ht u).2.2 x
  have :=value f
  obtain ⟨_,_,_,_,_,_,_,_,p,_,_,_⟩:=f
  have e0 {K L : Node} {a b : Int} (g : Path r t K L a b) : safe r t K := by
    induction g with
    | stay j => exact j
    | more _ _ ih => exact ih
  have :=lower (e0 p);omega

theorem remains (h : Range r t) (ht : t≤r) (bad : Counter r t) :
    ∃ P Q I J z d, port r t P I ∧ port r t Q J ∧ reservoir r t I J z d ∧
      z<loss t P+loss t Q ∧ 2*z<part r t P+part r t Q ∧
      ((part r t P=0 ∧ part r t Q=0 ∧ z<0) ∨
       (0<part r t P ∧ 0<part r t Q ∧ d≤ -2) ∨
       (0<part r t P+part r t Q ∧ (part r t P=0 ∨ part r t Q=0) ∧ 2*d<t-2)) := by
  have n : ∃ P Q I J z, port r t P I ∧ port r t Q J ∧ pool r t I J z ∧
      z<loss t P+loss t Q ∧ 2*z<part r t P+part r t Q := by
    by_cases a : ∃ P Q I J z, port r t P I ∧ port r t Q J ∧ pool r t I J z ∧
        z<loss t P+loss t Q ∧ 2*z<part r t P+part r t Q
    · exact a
    have b : divide r t (part r t) :=
      ⟨fun P I u=>⟨(allocated h ht u).1,(allocated h ht u).2.1⟩,
       fun P Q I J z u v g l=>Int.le_of_not_gt (fun k=>a ⟨_,_,_,_,_,u,v,g,l,k⟩)⟩
    exact False.elim ((division h ht).2 ⟨_,b⟩ bad)
  obtain ⟨P,Q,I,J,z,u,v,g,l,k⟩:=n
  obtain ⟨d,f⟩:=liftPool g
  refine ⟨P,Q,I,J,z,d,u,v,f,l,k,?_⟩
  have w:=(allocated h ht u).1;have w0:=(allocated h ht v).1
  have a:=mixedBound h ht u v f
  have b:=oneBound h ht u v f
  have y : reservoir r t J I z d := by
    obtain ⟨K,M,x,y,p,q,c,a,b,⟨x0,y0,j,m⟩,s,e⟩:=f
    exact ⟨M,K,y,x,q,p,c,b,a,⟨y0,x0,opposite j,by omega⟩,by omega,by omega⟩
  have c:=oneBound h ht v u y
  by_cases a1 : part r t P=0
  · by_cases b1 : part r t Q=0
    · exact .inl ⟨a1,b1,by omega⟩
    exact .inr (.inr ⟨by omega,.inl a1,by by_cases i : t-2≤2*d;have :=c (by omega) a1 i;omega;omega⟩)
  by_cases b1 : part r t Q=0
  · exact .inr (.inr ⟨by omega,.inr b1,by by_cases i : t-2≤2*d;have :=b (by omega) b1 i;omega;omega⟩)
  exact .inr (.inl ⟨by omega,by omega,by by_cases i : -1≤d;have :=a (by omega) (by omega) i;omega;omega⟩)
end E612.Oak
