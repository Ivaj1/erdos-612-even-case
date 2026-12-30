import AshPrice
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {P : Price} {s : List Int}

theorem interval (f : valid r t P) (v : Net r t A X Y B s)
    (a : Good r t A) (b : Good r t B) : P A X+P B Y≤2*s.sum := by
  induction v with
  | @one A X Y B h g =>
    simpa using f.2.2 A X B Y ⟨a,b,h,g⟩
  | @more A X Y B V W E s h g k j ih =>
    obtain ⟨_,c⟩:=front j
    have :=ih k.1 b
    have :=f.2.2 A X B Y ⟨a,k.1,h,g⟩
    have :=f.2.1 B Y B V ⟨k.1,_,g.rev⟩ ⟨k.1,_,c⟩ ⟨B,rfl,rfl,k,Int.le_refl _,Int.le_refl _⟩
    rw [List.sum_cons];omega

theorem converse (h : Range r t) (f : valid r t P) : ¬Counter r t := by
  apply (test h).mpr
  rintro n b ⟨A,X,Y,B,xs,l,_,g,⟨V,c,q,p⟩,⟨U,d,u,v⟩,rfl⟩
  have ne : xs≠[]:=by intro j;subst xs;simp at l;omega
  have j:=back (update (back (update g ne c p)) (by simpa using ne) d v)
  rw [List.reverse_reverse] at j
  obtain ⟨s,a,_,e⟩:=extract (n:=2*(n+1)) j (by omega)
  obtain ⟨_,m⟩:=front a;obtain ⟨_,k⟩:=rear a
  have :=f.1 V X ⟨q.1,_,m⟩ ⟨V,rfl,q,Int.le_refl _⟩
  have :=f.1 U Y ⟨u.1,_,k.rev⟩ ⟨U,rfl,u,Int.le_refl _⟩
  have :=interval f a q.1 u.1
  unfold toll at *;omega

theorem criterion (h : Range r t) :
    ¬Counter r t ↔ ∃ P, valid r t P ∧ regular r t P :=
  ⟨forward h,fun ⟨_,f,_⟩=>converse h f⟩

theorem signedCriterion (h : Range r t) (ht : t≤r) :
    ¬Counter r t ↔ ∃ P, valid r t P ∧ regular r t P ∧ signed r t P :=
  ⟨orient h ht,fun ⟨_,f,_⟩=>converse h f⟩
end E612.Ash
