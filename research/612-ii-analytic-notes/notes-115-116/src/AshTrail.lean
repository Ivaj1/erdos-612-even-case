import AshAssign
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range minInt)
variable {I J K M : Node} {F G : Fund}

inductive Trail (r t : Int) : Node → Node → Int → Prop where
| stay {I : Node} : safe r t I → Trail r t I I 0
| next {I J K : Node} {b c : Int} : Trail r t I J b → step r t J K c → Trail r t I K (b+c)

theorem ends (a : Trail r t I J b) : safe r t I ∧ safe r t J := by
  induction a with
  | stay h => exact ⟨h,h⟩
  | next _ g ih => exact ⟨ih.1,(stepOk g).2⟩

theorem follow (v : Budget r t F) (a : Trail r t I J b) : F I≤b+F J := by
  induction a with
  | stay => omega
  | next _ g ih => have :=v.move _ _ _ g;omega

structure Routing (r t : Int) (G : Fund) : Prop where
  seed : ∀ I, safe r t I → 0≤G I ∧ G I≤4*t-4
  zero : ∀ I, (¬∃ J b, need r t I J b) → G I=0
  charge : ∀ I J b, need r t I J b → b≤G I+G J
  endcap : ∀ I J b, Trail r t I J b → G I≤b+2*cap r t J.1
  jointly : ∀ I J K M b c d, Trail r t I K b → Trail r t J M c → supply r t K M d →
      G I+G J≤b+c+d

theorem exchange (a : need r t I J b) : need r t J I b := by
  obtain ⟨k,L,R,⟨g,e⟩,u,v⟩:=a
  exact ⟨k,R,L,⟨opposite g,by omega⟩,v,u⟩

theorem seed (h : Range r t) (p : ¬Counter r t) : ∃ G, Routing r t G := by
  classical
  obtain ⟨F,v,w⟩:=fund h p
  let G : Fund:=fun I=>if ∃ J b, need r t I J b then min (4*t-4) (F I) else 0
  have e (I : Node) (a : safe r t I) : 0≤G I ∧ G I≤4*t-4 ∧ G I≤F I := by
    have :=v.pos I a;have :=h.ht;unfold G;split <;> omega
  refine ⟨G,fun I a=>⟨(e I a).1,(e I a).2.1⟩,?_,?_,?_,?_⟩
  · intro I k;unfold G;exact ite_eq_right k
  · intro I J b k
    have u : ∃ J b, need r t I J b:=⟨_,_,k⟩
    have j : ∃ K c, need r t J K c:=⟨_,_,exchange k⟩
    have l:=needOk k;have :=v.pay I J b k
    have :=v.pos _ l.2.2.1;have :=v.pos _ l.2.2.2
    simp only [G,ite_eq_left u,ite_eq_left j];omega
  · intro I J b a
    have :=(e I (ends a).1).2.2;have :=follow v a;have :=w J (ends a).2;omega
  intro I J K M b c d a k l
  have :=(e I (ends a).1).2.2;have :=(e J (ends k).1).2.2
  have :=follow v a;have :=follow v k;have :=v.give K M d l;omega
end E612.Ash
