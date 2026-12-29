import QuoinAlternate
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

def alternating (r t : Int) (P : Cost) :=
  ∀ (A X Z B : Pt) (s : List Pt), width r t A.a → width r t B.a →
    side r t X → side r t Z → s≠[] → Scan r t A X s Z B → Alt r s →
    P A.a X.a-P Z.a B.a≤fee r t s

theorem clear (s : alternating r t W) (l : width r t A.a) (f : width r t B.a)
    (k : side r t X) (v : side r t Z) (e : xs≠[]) (p : Scan r t A X xs Z B) :
    W A.a X.a-W Z.a B.a≤fee r t xs := by
  generalize eq : xs.length=n
  induction n using Nat.strongRecOn generalizing xs A X Z B with
  | ind n ih =>
    rcases separate p e k.2 v.2 with a|⟨u,w,U,V,g,a,b,x,y,t1,t2⟩
    · exact s _ _ _ _ _ l f k v e p a
    have d1:=List.length_pos_iff.mpr a;have d2:=List.length_pos_iff.mpr b
    subst xs;rw [List.length_append] at eq
    have fv : width r t V.a:=⟨y.1.1,y.1.2.1⟩
    have fu : width r t U.a:=⟨x.1.1,x.1.2.1⟩
    have j1:=ih u.length (by omega) l fv k x a t1 rfl
    have j2:=ih w.length (by omega) fu f y v b t2 rfl
    rw [cat];omega

theorem test : fits r t W ↔ alternating r t W := by
  constructor
  · intro s A X Z B p l f k v e a _
    exact s _ _ _ _ _ ⟨l,f,A,X,Z,B,p,rfl,rfl,rfl,rfl,k,v,e,a,rfl⟩
  · intro s L x z R b a
    obtain ⟨l,f,A,X,Z,B,p,rfl,rfl,rfl,rfl,k,v,e,t,rfl⟩:=a
    exact clear s l f k v e t

theorem criterion (h : Range r t) :
    ¬Counter r t ↔ ∃ P, alternating r t P := by
  constructor
  · intro u
    obtain ⟨P,p⟩:=(classify (canonical h (j:=0) (by decide) (by have :=degree h;omega))).mp u
    exact ⟨P,test.mp p.1⟩
  · rintro ⟨P,g⟩ a
    obtain ⟨b,v,e⟩:=deep h a 1 (by decide)
    have :=test.mpr g _ _ _ _ _ v;omega

theorem sharp (h : Clock r t T j) :
    ¬Counter r t ↔ ∃ P, alternating r t P ∧ ∀ L x, t-bound T j L x≤P L x ∧ P L x≤bound T j x L := by
  rw [classify h];simp only [correct, test]
end E612.Quoin
