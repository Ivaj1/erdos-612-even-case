import ShoreShort
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

structure WithFixed (r : Int) (n : Nat) (t a b u v : Series) : Prop where
  line : Trail r n u v t
  same : u 0=a 0 ∧ v 0=b 0 ∧ u n=a n ∧ v n=b n
  fixed : ∀ j, j<n → t j<14 → u j=a j ∧ v j=b j ∧ u (j+1)=a (j+1) ∧ v (j+1)=b (j+1)

theorem itself (s : Trail r n a b t) : WithFixed r n t a b a b :=
  ⟨s,by simp,fun _ _ _ => by simp⟩

theorem sameMass (s : WithFixed r n t a b u v) : mass u v t n=mass a b t n := by
  obtain ⟨g,h,i,j⟩:=s.same
  unfold mass;rw [g,h,i,j]

theorem preserve (s : WithFixed r n t a b u v) (h : Loss r n a b t) :
    Loss r n u v t := by
  obtain ⟨e,j,k,g⟩:=s.same
  refine ⟨s.line,?_⟩
  rw [sameMass s,e,j,k,g]
  exact h.bad

theorem trans (s : WithFixed r n t a b u v) (w : WithFixed r n t u v c f) :
    WithFixed r n t a b c f := by
  refine ⟨w.line,by have := s.same;have :=w.same;omega,?_⟩
  intro j h e
  have :=s.fixed j h e;have :=w.fixed j h e;omega

def lob (a u : Series) : Series := fun i => min (a i) (u i)

theorem combine (s : WithFixed r n t a b u v) (w : WithFixed r n t a b c f) :
    WithFixed r n t a b (lob u c) (lob v f) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j h
    have l :=s.line.on j h;have g:=w.line.on j h
    unfold sector at l g
    unfold sector lob;omega
  · intro j h
    have e :=s.line.go j h
    by_cases bg : 14≤t j
    · exact meet e (w.line.go j h) bg
    obtain ⟨u1,v1,u2,v2⟩:=s.fixed j h (by omega)
    obtain ⟨c1,f1,c2,f2⟩:=w.fixed j h (by omega)
    unfold lob
    rw [←u1] at c1;rw [←u2] at c2;rw [←v1] at f1;rw [←v2] at f2
    simp only [c1,f1,c2,f2,Int.min_self];exact e
  · have := s.same;have :=w.same;unfold lob;omega
  intro j h e
  have :=s.fixed j h e;have :=w.fixed j h e;unfold lob;omega

def weight (a b : Series) : Nat → Int
| 0 => a 0+b 0
| k+1 => weight a b k + (a (k+1)+b (k+1))

theorem weightpos (s : Trail r n a b t) : 0≤weight a b n := by
  induction n with
  | zero => have :=s.on 0 (by omega);rw [weight];omega
  | succ n ih =>
    have := s.on (n+1) (by omega)
    have := ih (trim s (by omega));rw [weight];omega

theorem light (a b u v : Series) (n : Nat) :
    weight (lob a u) (lob b v) n≤weight a b n ∧
    (weight a b n≤weight (lob a u) (lob b v) n → ∀ j, j≤n → a j≤u j ∧ b j≤v j) := by
  induction n with
  | zero =>
    rw [weight,weight];unfold lob
    refine ⟨by omega,fun h j e => ?_⟩
    have : j=0 := by omega
    subst j;omega
  | succ n ih =>
    rw [weight,weight]
    simp only [lob] at *
    refine ⟨by omega,fun h j e => ?_⟩
    by_cases g : j=n+1
    · subst j;omega
    exact ih.2 (by omega) j (by omega)

def least (r : Int) (n : Nat) (t u v : Series) :=
  ∀ c f, WithFixed r n t u v c f → ∀ j, j≤n → u j≤c j ∧ v j≤f j

theorem bottom (s : Trail r n a b t) :
    ∃ u v, WithFixed r n t a b u v ∧ least r n t u v := by
  let P := fun k => ∃ u v, WithFixed r n t a b u v ∧ (weight u v n).toNat=k
  have e : P (weight a b n).toNat := ⟨a,b,itself s,rfl⟩
  obtain ⟨k,⟨u,v,h,eq⟩,w⟩:=short P e
  refine ⟨u,v,h,?_⟩
  intro c f g
  apply (light u v c f n).2
  have m:=combine h (trans h g)
  have :=weightpos m.line
  by_cases z : weight (lob u c) (lob v f) n<weight u v n
  · exact False.elim (w _ (by show (weight (lob u c) (lob v f) n).toNat<k;omega)
      ⟨_,_,m,rfl⟩)
  omega
end E612.Shore
