import LakeRank
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

structure Span (r A B C D k : Int) : Prop where
  start : 1≤B ∧ B≤A ∧ sector r A B ∧ 16≤r
  lower : 0≤k ∧ D≤C
  left : k+2≤A-C
  right : k+1≤D-B
  slope : A-C+10*k≤10*(D-B)
  dual : bound r A B C D k

inductive Plot (r : Int) : Int → Int → Int → Int → Int → Nat → Prop where
| stop {A B : Int} (a : B≤A) : Plot r A B A B 0 0
| move {A B X Y C D k I : Int} {n : Nat}
    (s : Span r A B X Y k) (t : Plot r X Y C D I n)
    (e : n=0 ∨ index r A B<index r X Y) : Plot r A B C D (k+I) (n+1)

variable {j i : Nat}

theorem one (s : Stage r A B C D p q w k N) : Span r A B C D k := by
  obtain ⟨_,_,_,_,f,_,_,b,t,v,l⟩ := first s
  obtain ⟨x,y,z⟩ := order s
  exact ⟨⟨b,s.start,t,l⟩,⟨f,v⟩,x,y,z,chargeStage s⟩

theorem join (s : Span r A B X Y k) (t : Span r X Y C D h)
    (e : index r A B=index r X Y) : Span r A B C D (k+h) := by
  have := s.start;have := t.start;have := s.lower;have := t.lower
  have := s.left;have := s.right;have := s.slope
  have := t.left;have := t.right;have := t.slope
  have g := (advance (r:=r) (A:=A) (B:=B) (C:=X) (D:=Y)
    (by omega) (by omega) (by omega) (by omega) (by omega)).2 e
  exact ⟨s.start,by omega,by omega,by omega,by omega,merge s.dual t.dual g⟩

theorem add (s : Span r A B X Y k) (g : Plot r X Y C D h i) :
    ∃ j, Plot r A B C D (k+h) j := by
  cases g with
  | stop v => exact ⟨_,.move s (.stop v) (.inl rfl)⟩
  | @move _ _ U V C D b c i t g e =>
    have := s.start;have := t.start;have := s.lower
    have := s.left;have := s.right
    have u := (advance (r:=r) (A:=A) (B:=B) (C:=X) (D:=Y)
      (by omega) (by omega) (by omega) (by omega) (by omega)).1
    by_cases f : index r A B=index r X Y
    · rw [←Int.add_assoc]
      exact ⟨_,.move (join s t f) g (by rw [f];exact e)⟩
    exact ⟨_,.move s (.move t g e) (.inr (by omega))⟩

theorem plot (s : Descent r A B C D k N i) :
    ∃ j, Plot r A B C D k j := by
  induction s with
  | stop a => exact ⟨_,.stop a⟩
  | move s t ih => obtain ⟨_,g⟩ := ih;exact add (one s) g

theorem count (s : Plot r A B C D k i) : i+index r A B≤67 := by
  induction s with
  | @stop A B _ => have := ceiling (r:=r) (A:=A) (B:=B);omega
  | @move A B X Y C D k I n s t e ih =>
    have := ceiling (r:=r) (A:=A) (B:=B)
    omega
end E612.Lake
