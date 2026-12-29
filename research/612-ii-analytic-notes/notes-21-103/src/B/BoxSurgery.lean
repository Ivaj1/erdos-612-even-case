import BoxCases
namespace E612.Boxes
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
abbrev Graph := Nat → Nat → Int → Prop

inductive Walk (G : Graph) : Nat → Nat → List Nat → Int → Prop where
  | stop (x) : Walk G x x [] 0
  | more {x y z c d s} : G x y c → Walk G y z s d → Walk G x z (x::s) (c+d)

variable {G : Graph} {x y z a b W : Nat} {s t : List Nat} {c d : Int}

theorem cat (p : Walk G x y s c) (q : Walk G y z t d) :
    Walk G x z (s++t) (c+d) := by
  induction p with
  | stop => simpa using q
  | more e _ ih => rw [Int.add_assoc,List.cons_append];exact .more e (ih q)

theorem divide (p : Walk G x y s c) (h : z∈s) :
    ∃ l u g j, Walk G x z l g ∧ Walk G z y u j ∧ 0<u.length ∧
      l.length+u.length=s.length ∧ g+j=c := by
  induction p with
  | stop => contradiction
  | @more x a b e f l m w ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[],_,0,_,.stop _,.more m w,by simp,by simp,by simp⟩
    obtain ⟨i,j,k,t,c,u,v,g,r⟩ := ih h
    exact ⟨_,_,_,_,.more m c,u,v,by simp;omega,by omega⟩

theorem surgery (p : Walk G x y s c) (h : ¬s.Nodup) :
    ∃ z l u g j, Walk G z z l g ∧ Walk G x y u j ∧ 0<l.length ∧ 0<u.length ∧
      l.length+u.length=s.length ∧ g+j=c := by
  induction p with
  | stop => exact False.elim (h (by simp))
  | @more x a b e f l m w ih =>
    by_cases k : x∈l
    · obtain ⟨i,j,k,t,c,u,v,g,r⟩ := divide w k
      exact ⟨x,_,_,_,_,.more m c,u,by simp,v,by simp;omega,by omega⟩
    have hl : ¬l.Nodup := fun v => h (List.nodup_cons.mpr ⟨k,v⟩)
    obtain ⟨z,i,j,k,t,c,u,v,_,g,r⟩ := ih hl
    exact ⟨z,_,_,_,_,c,.more m u,v,by simp,by simp;omega,by omega⟩

theorem shrink (p : Walk G x x s c) (h : c<0) (k : Nat) (l : s.length≤k) :
    ∃ z t d, Walk G z z t d ∧ t.Nodup ∧ d<0 := by
  induction k generalizing x s c with
  | zero =>
    have := List.length_eq_zero_iff.mp (show s.length=0 by omega)
    subst s; cases p; omega
  | succ k ih =>
    by_cases n : s.Nodup
    · exact ⟨x,s,c,p,n,h⟩
    obtain ⟨z,t,u,d,e,w,v,i,j,a,b⟩ := surgery p n
    by_cases g : d<0
    · exact ih w g (by omega)
    exact ih v (by omega) (by omega)

theorem subRange (p : Walk G x y s c) (h : ∀ u v m, G u v m → u<W) :
    s ⊆ List.range W := by
  induction p with
  | stop => simp
  | more e _ ih =>
    intro i l
    rcases List.mem_cons.mp l with rfl|v
    · exact List.mem_range.mpr (h _ _ _ e)
    exact ih v

theorem short (p : Walk G x x s c) (h : c<0) (b : ∀ u v m, G u v m → u<W) :
    ∃ z t d, Walk G z z t d ∧ t.Nodup ∧ t.length≤W ∧ d<0 := by
  obtain ⟨z,t,d,q,n,e⟩ := shrink p h s.length (Nat.le_refl _)
  have j := n.length_le_of_subset (subRange q b)
  rw [List.length_range] at j
  exact ⟨z,t,d,q,n,j,e⟩

theorem potential (p : Walk G x y s c) (F : Nat → Int)
    (a : ∀ u v m, G u v m → F v-F u≤m) : F y-F x≤c := by
  induction p with
  | stop => omega
  | more e _ ih => have := a _ _ _ e;omega

end E612.Boxes
