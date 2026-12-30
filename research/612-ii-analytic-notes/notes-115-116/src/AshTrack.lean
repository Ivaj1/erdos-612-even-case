import AshExamples
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {I J K : Node}

theorem merge (h : Trail r t I J b) (a : Trail r t J K c) : Trail r t I K (b+c) := by
  induction a with
  | stay => rw [Int.add_zero];exact h
  | next _ g ih => rw [←Int.add_assoc];exact .next ih g

theorem voidFace (g : Good r t A) (u : 2*X.a+A.a<t*(3*r-1)+1 ∨
    2*r*(2*X.a+A.a-t*(3*r-1))<A.a) : ¬fits r t A X := by
  rintro ⟨V,c,k,l⟩
  have e:=k.2.1;have :=k.1.2.2.1
  have z:=Int.mul_le_mul_of_nonneg_right k.1.2.2.2.2.1 (show 0≤V.u by omega)
  have :=k.1.2.2.2.2.2.2
  rw [show 2*X.a+A.a-t*(3*r-1)=V.u by omega] at u
  omega

deriving instance DecidableEq for Pt
instance decCheck (r t : Int) (X Y Z : Pt) : Decidable (Check r t X Y Z) := by
  unfold Check Good;infer_instance

abbrev Code := List (Pt × Pt × Pt)
def traceOK (r t : Int) (A X : Pt) : Code → Pt → Pt → Int → Bool
  | [], B, Y, z => decide (A=B ∧ X=Y ∧ z=0)
  | (Y,B,V)::s, W, Z, z =>
    decide (Check r t A X Y ∧ Check r t X Y B ∧ Check r t Y B V ∧
      2*Y.a+B.a<t*(3*r-1)+1) &&
      traceOK r t B V s W Z (z-2*(X.u+Y.u-2*t))

theorem route {s : Code} (h : Range r t) (ht : t≤r) (k : safe r t (A,X))
    (liveEnd : live r t B Y) (c : traceOK r t A X s B Y b=true) :
    Trail r t (A,X) (B,Y) b := by
  induction s generalizing A X b with
  | nil =>
    simp only [traceOK,decide_eq_true_eq] at c
    obtain ⟨rfl,rfl,rfl⟩:=c;exact .stay k
  | cons a s ih =>
    obtain ⟨L,R,Z⟩:=a
    rw [traceOK,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨⟨e,f,g,u⟩,y⟩:=c
    have n : ¬fits r t R L := voidFace g.1 (.inl u)
    have o : ∃ V, Check r t R Z V := by
      cases s with
      | nil =>
        simp only [traceOK,decide_eq_true_eq] at y
        obtain ⟨rfl,rfl,_⟩:=y
        exact liveEnd.2
      | cons a s =>
        obtain ⟨P,Q,T⟩:=a
        rw [traceOK,Bool.and_eq_true,decide_eq_true_eq] at y
        exact ⟨P,y.1.1⟩
    obtain ⟨_,j⟩:=o
    have w : safe r t (R,Z) := ⟨⟨g.1,_,j⟩,(alternative h.hr ht f g j).resolve_left n⟩
    have t0 : step r t (A,X) (R,Z) (2*(X.u+L.u-2*t)) :=
      ⟨k,(R,L),⟨⟨k.1.1,g.1,e,f⟩,rfl⟩,n,⟨R,rfl,rfl,g,Int.le_refl _,Int.le_refl _⟩,w⟩
    have a0:=merge (.next (.stay k) t0) (ih w y)
    rw [show 0+2*(X.u+L.u-2*t)+(b-2*(X.u+L.u-2*t))=b by omega] at a0
    exact a0
end E612.Ash
