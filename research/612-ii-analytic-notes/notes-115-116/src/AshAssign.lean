import AshTypes
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range minInt)
variable {I J K M : Node} {F G : Fund}

def recovers (r t : Int) (F G : Fund) :=
  (∀ I, safe r t I → G I=F I) ∧
  ∀ I : Node, live r t I.1 I.2 → ¬fits r t I.1 I.2 →
    (∃ J, off r t I J ∧ G I= -F J) ∧ (∀ J, off r t I J → 0≤G I+F J)

theorem recover (h : Range r t) (ht : t≤r) (v : Budget r t F) :
    ∃ G, recovers r t F G := by
  classical
  have each (I : Node) : ∃ z : Int, (safe r t I → z=F I) ∧
      (live r t I.1 I.2 → ¬fits r t I.1 I.2 →
        (∃ J, off r t I J ∧ z= -F J) ∧ (∀ J, off r t I J → 0≤z+F J)) := by
    by_cases l : live r t I.1 I.2
    · by_cases e : fits r t I.1 I.2
      · exact ⟨F I,fun _=>rfl,fun _ u=>False.elim (u e)⟩
      obtain ⟨J,a⟩:=partner h ht l e
      let pred (b : Int) := ∃ K, off r t I K ∧ b=F K
      have z (b : Int) (f : pred b) : 0≤b := by
        obtain ⟨K,p,rfl⟩:=f;exact v.pos K p.2.2
      obtain ⟨b,⟨K,d,m⟩,u⟩:=minInt z (show pred (F J) from ⟨J,a,rfl⟩)
      exact ⟨-b,fun c=>False.elim (e c.2),fun _ _=>⟨⟨K,d,by omega⟩,fun U q=>by
        have :=u _ ⟨U,q,rfl⟩;omega⟩⟩
    exact ⟨0,fun c=>False.elim (l c.1),fun a=>False.elim (l a)⟩
  exact ⟨fun I=>Classical.choose (each I),fun I=>(Classical.choose_spec (each I)).1,
    fun I=>(Classical.choose_spec (each I)).2⟩

theorem combine (h : Range r t) (ht : t≤r) (v : Budget r t F) (u : recovers r t F G)
    (l : live r t A X) (w : live r t B Y) (e : link r t A X B Y) : 0≤G (A,X)+G (B,Y) := by
  by_cases a : fits r t A X
  · have s : safe r t (A,X):=⟨l,a⟩
    rw [u.1 _ s]
    by_cases b : fits r t B Y
    · have j : safe r t (B,Y):=⟨w,b⟩
      rw [u.1 _ j];have :=v.pos _ s;have :=v.pos _ j;omega
    rw [Int.add_comm];exact (u.2 (B,Y) w b).2 (A,X) ⟨b,swap e,s⟩
  have j : safe r t (B,Y):=⟨w,(choice h.hr ht l w e).resolve_left a⟩
  rw [u.1 _ j];exact (u.2 (A,X) l a).2 (B,Y) ⟨a,e,j⟩

theorem settle (v : Budget r t F) (u : recovers r t F G) (e : edge r t I J b) :
    G I+G J≤b := by
  have a:=on e.1;have j:=on (opposite e.1)
  have d : edge r t J I b:= ⟨opposite e.1,by have :=e.2;omega⟩
  by_cases x : fits r t I.1 I.2
  · have s : safe r t I:=⟨a,x⟩
    rw [u.1 I s]
    by_cases y : fits r t J.1 J.2
    · have k : safe r t J:=⟨j,y⟩
      rw [u.1 J k];exact v.give I J b ⟨s,k,e⟩
    obtain ⟨K,q,r0⟩:=(u.2 J j y).1
    have :=v.move I K b ⟨s,J,e,q⟩;omega
  obtain ⟨K,q,r0⟩:=(u.2 I a x).1
  by_cases y : fits r t J.1 J.2
  · have k : safe r t J:=⟨j,y⟩
    rw [u.1 J k];have :=v.move J K b ⟨k,I,d,q⟩;omega
  obtain ⟨M,w,z⟩:=(u.2 J j y).1
  by_cases p : b<0
  · have :=v.pay K M (-b) ⟨by omega,I,J,by rw [Int.neg_neg];exact e,q,w⟩;omega
  have :=v.pos K q.2.2;have :=v.pos M w.2.2;omega

theorem bank (h : Range r t) (ht : t≤r) (v : Budget r t F) : ¬Counter r t := by
  obtain ⟨G,u⟩:=recover h ht v
  apply converse h (P:=fun A X=>G (A,X))
  refine ⟨?_,fun A X B Y=>combine h ht v u,?_⟩
  · intro A X l a;have s : safe r t (A,X):=⟨l,a⟩
    dsimp only;rw [u.1 _ s];exact v.pos _ s
  intro A X B Y e
  exact settle (I:=(A,X)) (J:=(B,Y)) v u ⟨e,rfl⟩
end E612.Ash
