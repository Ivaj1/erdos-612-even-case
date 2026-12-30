import AshTrail
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range minInt)
variable {I J K M : Node} {F G : Fund}

def paths (r t : Int) (G : Fund) (I : Node) (x : Int) :=
  x=0 ∨ ∃ J b, Trail r t J I b ∧ x=b-G J

theorem carry (a : Routing r t G) :
    ∃ F, Budget r t F ∧ ∀ I, leastVal (paths r t G I) (-F I) := by
  have each (I : Node) : ∃ z, leastVal (paths r t G I) z := by
    refine minInt (b:=min 0 (-2*cap r t I.1)) ?_ (show paths r t G I 0 from .inl rfl)
    rintro x (rfl|⟨J,b,h,rfl⟩)
    · omega
    have :=a.endcap J I b h;omega
  let F : Fund:=fun I=> -Classical.choose (each I)
  have exactF (I : Node) : leastVal (paths r t G I) (-F I) := by
    unfold F;rw [Int.neg_neg];exact Classical.choose_spec (each I)
  have pos (I : Node) : 0≤F I := by have :=(exactF I).2 _ (.inl rfl);omega
  have above (I : Node) (l : safe r t I) : G I≤F I := by
    have z:=(exactF I).2 _ (.inr ⟨I,0,.stay l,rfl⟩);omega
  have att (I : Node) (l : safe r t I) : ∃ J b, Trail r t J I b ∧ F I=G J-b := by
    rcases (exactF I).1 with u|⟨J,b,h,e⟩
    · have :=(a.seed I l).1;have :=above I l;exact ⟨I,0,.stay l,by omega⟩
    exact ⟨J,b,h,by omega⟩
  refine ⟨F,⟨fun I _=>pos I,?_,?_,?_⟩,exactF⟩
  · intro K M d e
    obtain ⟨I,b,h,z⟩:=att K e.1
    obtain ⟨J,c,g,y⟩:=att M e.2.1
    have :=a.jointly I J K M b c d h g e;omega
  · intro J K c y
    obtain ⟨I,b,h,z⟩:=att J (stepOk y).1
    have :=(exactF K).2 _ (.inr ⟨I,b+c,.next h y,rfl⟩);omega
  intro I J b h
  have :=a.charge I J b h;have :=above I (needOk h).2.2.1;have :=above J (needOk h).2.2.2
  omega

theorem globalRule (h : Range r t) (ht : t≤r) :
    ¬Counter r t ↔ ∃ G, Routing r t G := by
  refine ⟨seed h,?_⟩
  rintro ⟨G,a⟩;obtain ⟨F,b,_⟩:=carry a;exact bank h ht b

theorem nine (hr : 16≤r) : ¬Counter r 9 ↔ ∃ G, Routing r 9 G :=
  globalRule ⟨by omega,by omega⟩ (by omega)
theorem twelve : ¬Counter 12 10 ↔ ∃ G, Routing 12 10 G :=
  globalRule ⟨by omega,by omega⟩ (by omega)
end E612.Ash
