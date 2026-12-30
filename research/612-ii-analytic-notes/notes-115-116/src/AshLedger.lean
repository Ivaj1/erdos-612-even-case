import AshCap
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range minInt)
abbrev Price := Pt → Pt → Int
def out (r t : Int) (A X : Pt) (b : Int) := b=cap r t A ∨ (live r t A X ∧ arm r t A X b)
def arrive (r t : Int) (A X : Pt) (b : Int) :=
  b=cap r t A ∨ (b=0 ∧ fits r t A X) ∨
  ∃ B Y, link r t A X B Y ∧ live r t B Y ∧ arm r t B Y b

def leastVal (u : Int → Prop) (b : Int) := u b ∧ ∀ c, u c → b≤c

theorem bottom (h : Range r t) (p : ¬Counter r t) :
    ∃ D E : Price, (∀ A X, leastVal (out r t A X) (D A X)) ∧
      (∀ A X, leastVal (arrive r t A X) (E A X)) := by
  have a (A X : Pt) : ∃ u, leastVal (out r t A X) u := by
    refine minInt (b:=min (cap r t A) (-cap r t A)) ?_ (show out r t A X (cap r t A) from .inl rfl)
    rintro b (rfl|⟨j,y⟩)
    · omega
    have :=cover h p j y;omega
  have b (A X : Pt) : ∃ u, leastVal (arrive r t A X) u := by
    refine minInt (b:=min (cap r t A) (-cap r t A)) ?_ (show arrive r t A X (cap r t A) from .inl rfl)
    rintro b (rfl|⟨rfl,_⟩|⟨B,Y,⟨Q,k,j,_⟩,d,y⟩)
    · omega
    · omega
    have :=cover h p d y
    unfold cap extra at *;omega
  exact ⟨fun A X=>Classical.choose (a A X),fun A X=>Classical.choose (b A X),
    fun A X=>Classical.choose_spec (a A X),fun A X=>Classical.choose_spec (b A X)⟩

theorem place (h : Range r t) (p : ¬Counter r t) (j : live r t A X)
    (f : leastVal (out r t A X) b) (g : leastVal (arrive r t A X) c) :
    -2*cap r t A≤b-c ∧ b-c≤2*cap r t A ∧ (fits r t A X → 0≤b-c) := by
  have a:=capOk h j.1
  have ub:=f.2 _ (.inl rfl)
  have uc:=g.2 _ (.inl rfl)
  have v : -cap r t A≤b := by
    rcases f.1 with e|⟨d,u⟩
    · omega
    exact cover h p d u
  have w : -cap r t A≤c := by
    rcases g.1 with e|⟨e,l⟩|⟨B,Y,⟨Q,k,l,_⟩,d,u⟩
    · omega
    · omega
    have :=cover h p d u
    unfold cap extra at *;omega
  refine ⟨by omega,by omega,?_⟩
  intro z
  have :=g.2 _ (.inr (.inl ⟨rfl,z⟩))
  rcases f.1 with e|⟨_,Y,B,xs,k,y,q,rfl⟩
  · omega
  have d : 0≤toll r t A xs B := Int.le_of_not_gt (fun u=>p (reflect y k z q u))
  omega

theorem across (j : live r t A X) (k : live r t B Y) (l : link r t A X B Y)
    (f : leastVal (out r t A X) b) (g : leastVal (arrive r t B Y) c) : c≤b := by
  apply g.2
  rcases f.1 with e|⟨d,y⟩
  · left;obtain ⟨Q,u,v,_⟩:=l;unfold cap extra at *;omega
  exact .inr (.inr ⟨A,X,swap l,d,y⟩)

theorem send (h : Range r t) (l : gap r t A X B Y)
    (f : leastVal (out r t A X) b) (g : leastVal (arrive r t B Y) c) :
    b≤X.u+Y.u-2*t+c := by
  apply f.2
  right;refine ⟨on l,?_⟩
  rcases g.1 with rfl|⟨rfl,z⟩|⟨F,Z,v,_,y⟩
  · exact terminal h l
  · exact ⟨Y,B,[X,Y],by simp,⟨rfl,Y,l.2.2.1,rfl,B,l.2.2.2,rfl,rfl⟩,z,
      by rw [atom l.2.2.1 l.2.2.2,Int.add_zero]⟩
  exact chain l v y
end E612.Ash
