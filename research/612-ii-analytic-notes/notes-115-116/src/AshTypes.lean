import AshSix
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
abbrev Node := Pt × Pt
abbrev Fund := Node → Int
variable {I J K M : Node} {F : Fund}

def safe (r t : Int) (I : Node) := live r t I.1 I.2 ∧ fits r t I.1 I.2
def off (r t : Int) (I J : Node) :=
  ¬fits r t I.1 I.2 ∧ link r t I.1 I.2 J.1 J.2 ∧ safe r t J
def edge (r t : Int) (I J : Node) (b : Int) :=
  gap r t I.1 I.2 J.1 J.2 ∧ b=2*(I.2.u+J.2.u-2*t)
def supply (r t : Int) (I J : Node) (b : Int) :=
  safe r t I ∧ safe r t J ∧ edge r t I J b
def step (r t : Int) (I J : Node) (b : Int) :=
  safe r t I ∧ ∃ K, edge r t I K b ∧ off r t K J
def need (r t : Int) (I J : Node) (b : Int) :=
  0<b ∧ ∃ K M, edge r t K M (-b) ∧ off r t K I ∧ off r t M J

structure Budget (r t : Int) (F : Fund) : Prop where
  pos : ∀ I, safe r t I → 0≤F I
  give : ∀ I J b, supply r t I J b → F I+F J≤b
  move : ∀ I J b, step r t I J b → F I≤b+F J
  pay : ∀ I J b, need r t I J b → b≤F I+F J

theorem supplyOk (hr : 2≤r) (g : supply r t I J b) : 0≤b := by
  obtain ⟨a,z,⟨_,_,f,k⟩,rfl⟩:=g
  have :=both hr f k a.2 z.2;omega

theorem needOk (g : need r t I J b) : 0<b ∧ b≤4*t-4 ∧ safe r t I ∧ safe r t J := by
  obtain ⟨e,K,M,⟨⟨_,_,f,k⟩,d⟩,u,v⟩:=g
  have :=f.1.2.2.1;have :=k.1.2.2.1
  exact ⟨e,by omega,u.2.2,v.2.2⟩

theorem stepOk (g : step r t I J b) : safe r t I ∧ safe r t J := by
  obtain ⟨e,K,_,u⟩:=g;exact ⟨e,u.2.2⟩

theorem fund (h : Range r t) (p : ¬Counter r t) :
    ∃ F : Fund, Budget r t F ∧ ∀ I : Node, safe r t I → F I≤2*cap r t I.1 := by
  obtain ⟨P,v,u⟩:=forward h p
  let G : Fund:=fun I=>P I.1 I.2
  have c {I J : Node} {b : Int} (g : edge r t I J b) : G I+G J≤b := by
    obtain ⟨k,rfl⟩:=g;exact v.2.2 _ _ _ _ k
  have d {I J : Node} (w : live r t I.1 I.2) (g : off r t I J) : 0≤G I+G J :=
    v.2.1 _ _ _ _ w g.2.2.1 g.2.1
  refine ⟨G,⟨fun I a=>v.1 _ _ a.1 a.2,fun I J b a=>c a.2.2,?_,?_⟩,fun I a=>(u.1 _ _ a.1).2⟩
  · rintro I J b ⟨_,K,e,l⟩;have :=c e;have :=d (on (opposite e.1)) l;omega
  rintro I J b ⟨_,K,M,e,l,j⟩;have :=c e
  have :=d (on e.1) l;have :=d (on (opposite e.1)) j;omega

theorem partner (h : Range r t) (ht : t≤r) (a : live r t I.1 I.2) (u : ¬fits r t I.1 I.2) :
    ∃ J, off r t I J := by
  obtain ⟨j0,_,c⟩:=a
  obtain ⟨P,V,e,l,⟨Q,q,g,m⟩,k,_⟩:=pave h j0 c.1
  have w : live r t V Q := ⟨k.1,_,g⟩
  have j : link r t I.1 I.2 V Q := ⟨V,e,rfl,(leCheck k q m).rev,l,Int.le_refl _⟩
  exact ⟨(V,Q),u,j,w,(choice h.hr ht ⟨j0,_,c⟩ w j).resolve_left u⟩
end E612.Ash
