import BirchPrice
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}
variable {F : Nat → Nat} {R : Nat → Nat → Prop}

def hit (n : Nat) (R : Nat → Nat → Prop) (i j : Nat) :=
  j=i+n+1 ∨ ∃ s l, i≤s ∧ R s l ∧ j=s+l

structure Next (n : Nat) (R : Nat → Nat → Prop) (F : Nat → Nat) : Prop where
  attained : ∀ i, hit n R i (F i)
  first : ∀ i j, hit n R i j → F i≤j
  mono : ∀ i j, i≤j → F i≤F j
  loop : ∀ i, F (i+n)=F i+n

theorem minimum {P : Nat → Prop} {b : Nat} (v : P b) :
    ∃ j, P j ∧ ∀ k, P k → j≤k := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ i, i<b ∧ P i
    · obtain ⟨i,u,f⟩:=h;exact ih i u f
    refine ⟨b,v,?_⟩
    intro k e
    by_cases l : k<b
    · exact False.elim (h ⟨k,l,e⟩)
    omega

theorem start (loop : ∀ i l, R (i+n) l ↔ R i l) : ∃ F, Next n R F := by
  have h (i : Nat) := minimum (P:=hit n R i) (b:=i+n+1) (Or.inl rfl)
  let F (i : Nat) := Classical.choose (h i)
  have a (i : Nat) : hit n R i (F i) := (Classical.choose_spec (h i)).1
  have m (i j : Nat) : hit n R i j → F i≤j := (Classical.choose_spec (h i)).2 j
  refine ⟨F,a,m,?_,?_⟩
  · intro i j e
    rcases a j with b|⟨s,l,u,v,r⟩
    · have :=m i (i+n+1) (Or.inl rfl);omega
    exact m i _ (Or.inr ⟨s,l,by omega,v,r⟩)
  intro i
  apply Nat.le_antisymm
  · apply m
    rcases a i with b|⟨s,l,u,v,r⟩
    · left;omega
    exact Or.inr ⟨s+n,l,by omega,(loop s l).mpr v,by omega⟩
  rcases a (i+n) with b|⟨s,l,u,v,r⟩
  · have :=m i (i+n+1) (Or.inl rfl);omega
  have w : R (s-n) l := (loop (s-n) l).mp (by rwa [show s-n+n=s by omega])
  have :=m i (s-n+l) (Or.inr ⟨s-n,l,by omega,w,rfl⟩)
  omega

def jumpTo (F : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => jumpTo F (F i) k

theorem tailJump (F : Nat → Nat) (i k : Nat) :
    jumpTo F i (k+1)=F (jumpTo F i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [jumpTo,ih,show jumpTo F i (k+1)=jumpTo F (F i) k by rfl]

theorem monoJump (v : Next n R F) (h : i≤j) (k : Nat) :
    jumpTo F i k≤jumpTo F j k := by
  induction k with
  | zero => exact h
  | succ k ih => rw [tailJump,tailJump];exact v.mono _ _ ih

theorem loopJump (v : Next n R F) (i k : Nat) :
    jumpTo F (i+n) k=jumpTo F i k+n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tailJump,tailJump,ih,v.loop]
end E612.Birch
