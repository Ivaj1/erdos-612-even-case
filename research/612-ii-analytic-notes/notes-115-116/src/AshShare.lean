import AshOuter
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {I J K M : Node}
def size (r t : Int) (I : Node) := I.1.a+2*I.2.a-t*(3*r-1)
def share (r t : Int) (I : Node) :=
  min (4*t-4) (2 * max 0 (size r t I-t))

theorem flankPay (hr : 2≤r) (e : 4*t-4≤3*r) (n : need r t I J b) :
    b≤share r t I+share r t J := by
  have ok:=needOk n
  obtain ⟨p,K,M,⟨⟨_,_,a,d⟩,g⟩,⟨f,⟨Q,u,v,h,y,_⟩,_⟩,⟨l,⟨P,i,j,m,w,_⟩,_⟩⟩:=n
  have notQ : ¬fits r t Q K.2:=fun z=>f (below z u y)
  have notP : ¬fits r t P M.2:=fun z=>l (below z i w)
  have z:=flanks hr e (leCheck a u y) (leCheck d.rev i w).rev h m (by omega) notQ notP
  have :=a.2.1;have :=d.2.1;have :=h.2.1;have :=m.2.1
  unfold share size;omega

noncomputable def initial (r t : Int) (I : Node) : Int := by
  classical
  exact if ∃ J b, need r t I J b then share r t I else 0

theorem start (h : Range r t) (e : 4*t-4≤3*r) :
    (∀ I, safe r t I → 0≤initial r t I ∧ initial r t I≤4*t-4) ∧
    (∀ I, (¬∃ J b, need r t I J b) → initial r t I=0) ∧
    (∀ I J b, need r t I J b → b≤initial r t I+initial r t J) := by
  refine ⟨?_,?_,?_⟩
  · intro I a;have :=h.ht;unfold initial share;split <;> omega
  · intro I g;unfold initial;exact ite_eq_right g
  intro I J b n
  have u : ∃ K c, need r t I K c:=⟨_,_,n⟩
  have v : ∃ K c, need r t J K c:=⟨_,_,exchange n⟩
  simp only [initial,ite_eq_left u,ite_eq_left v]
  exact flankPay h.hr e n

def tests (r t : Int) (G : Fund) :=
  (∀ I J b, Trail r t I J b → G I≤b+2*cap r t J.1) ∧
  (∀ I J K M b c d, Trail r t I K b → Trail r t J M c → supply r t K M d →
      G I+G J≤b+c+d)

theorem enough (h : Range r t) (ht : t≤r) (e : 4*t-4≤3*r)
    (f : tests r t (initial r t)) : ¬Counter r t := by
  have v:=start h e
  exact (globalRule h ht).2 ⟨initial r t,v.1,v.2.1,v.2.2,f.1,f.2⟩
end E612.Ash
