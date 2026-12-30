import AshLedger
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {P : Price}
def valid (r t : Int) (P : Price) :=
  (∀ A X, live r t A X → fits r t A X → 0≤P A X) ∧
  (∀ A X B Y, live r t A X → live r t B Y → link r t A X B Y → 0≤P A X+P B Y) ∧
  (∀ A X B Y, gap r t A X B Y → P A X+P B Y≤2*(X.u+Y.u-2*t))

def regular (r t : Int) (P : Price) :=
  (∀ A X, live r t A X → -2*cap r t A≤P A X ∧ P A X≤2*cap r t A) ∧
  (∀ A B X, live r t A X → live r t B X → A.a=B.a →
    Large.tax r X A≤Large.tax r X B → P A X≤P B X)

theorem mono (a : live r t A X) (b : live r t B X) (q : A.a=B.a)
    (g : Large.tax r X A≤Large.tax r X B)
    (j : leastVal (out r t A X) x) (k : leastVal (out r t B X) y)
    (v : leastVal (arrive r t A X) p) (w : leastVal (arrive r t B X) z) :
    x-p≤y-z := by
  have m : x≤y := by
    apply j.2
    rcases k.1 with e|⟨_,U,V,l,f,h,u,d⟩
    · left;unfold cap extra at *;omega
    right;exact ⟨a,U,V,l,f,update h f q g,u,by unfold toll at *;omega⟩
  have n : z≤p := by
    apply w.2
    rcases v.1 with e|⟨u,f⟩|⟨C,Y,⟨Q,c,d,l,s,i⟩,k0,e⟩
    · left;unfold cap extra at *;omega
    · exact .inr (.inl ⟨u,below f q g⟩)
    exact .inr (.inr ⟨C,Y,⟨Q,c.trans q,d,l,by omega,i⟩,k0,e⟩)
  omega

theorem forward (h : Range r t) (p : ¬Counter r t) :
    ∃ P, valid r t P ∧ regular r t P := by
  obtain ⟨D,E,o,i⟩:=bottom h p
  refine ⟨fun A X=>D A X-E A X,⟨?_,?_,?_⟩,?_,?_⟩
  · intro A X a;exact (place h p a (o A X) (i A X)).2.2
  · intro A X B Y a b g
    have :=across a b g (o A X) (i B Y)
    have :=across b a (swap g) (o B Y) (i A X)
    dsimp only;omega
  · intro A X B Y g
    have :=send h g (o A X) (i B Y)
    have :=send h (opposite g) (o B Y) (i A X)
    dsimp only;omega
  · intro A X a;have v:=place h p a (o A X) (i A X);exact ⟨v.1,v.2.1⟩
  · intro A B X a b q g;exact mono a b q g (o A X) (o B X) (i A X) (i B X)

def signed (r t : Int) (P : Price) :=
  ∀ A X, live r t A X → ¬fits r t A X → P A X≤0

theorem orient (h : Range r t) (ht : t≤r) (p : ¬Counter r t) :
    ∃ P, valid r t P ∧ regular r t P ∧ signed r t P := by
  classical
  obtain ⟨P,g,z⟩:=forward h p
  let F : Price:=fun A X=>if fits r t A X then P A X else min 0 (P A X)
  have u (A X : Pt) : F A X≤P A X := by unfold F;split <;> omega
  refine ⟨F,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro A X a b;simp only [F,ite_eq_left b];exact g.1 A X a b
  · intro A X B Y a b k
    have := g.2.1 A X B Y a b k
    rcases choice h.hr ht a b k with e|e
    · have :=g.1 A X a e;simp only [F,ite_eq_left e];split <;> omega
    have :=g.1 B Y b e;simp only [F,ite_eq_left e];split <;> omega
  · intro A X B Y c;have :=g.2.2 A X B Y c
    have :=u A X;have :=u B Y;omega
  · intro A X a;have :=z.1 A X a;have :=capOk h a.1
    unfold F;split <;> omega
  · intro A B X a b e l;have :=z.2 A B X a b e l
    by_cases f : fits r t A X
    · simp only [F,ite_eq_left f,ite_eq_left (below f e l)];omega
    simp only [F,ite_eq_right f];split <;> omega
  intro A X a b;simp only [F,ite_eq_right b];omega
end E612.Ash
