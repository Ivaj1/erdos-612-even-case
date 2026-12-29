import CoralPlan
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem eqMix (f : Mix r x L h n g) (i : X=x) (j : Y=L) (d : a=h) (e : b=n)
    (l : c=g) : Mix r X Y a b c := by rwa [i,j,d,e,l]

theorem prepend (v : Span r x L a b)
    (t : Mix r (x-13*a-13*b) (L+a+2*b) h n g) :
    Mix r x L (a+h) (b+n) g := by
  induction v with
  | stop ok lo hi => apply eqMix t <;> omega
  | @move x L u a b v f tail ih =>
    have t1:=ih (by apply eqMix t <;> omega)
    rcases f with rfl|rfl
    · apply eqMix (Mix.N v t1) <;> omega
    apply eqMix (Mix.H v t1) <;> omega

theorem single (v : Span r x L a b) : Mix r x L a b 0 := by
  have t:=spanEnd v
  have :=required v
  have z:=prepend v (Mix.stop t.1 t.2 (by unfold region at this;omega))
  apply eqMix z <;> omega

theorem attach (hr : 16≤r) (b0 : Gblock r x L g)
    (t : Mix r (x-12*g) (L-g) h n c) : Mix r x L h n (g+c) := by
  have aux (i : Nat) (x L g : Int) (e : g=i) (s : Gblock r x L g)
      (t : Mix r (x-12*g) (L-g) h n c) : Mix r x L h n (g+c) := by
    induction i generalizing x L g with
    | zero => apply eqMix t <;> omega
    | succ i ih =>
      obtain ⟨v,u⟩:=turnDown hr s (by omega)
      have :=ih _ _ _ (by omega) u (by apply eqMix t <;> omega)
      apply eqMix (Mix.G v this) <;> omega
  exact aux g.toNat _ _ _ (by have :=b0.1;omega) b0 t

theorem assemble (hr : 16≤r) (f : phases r x L a b c g)
    (t : Sorted r (x-13*a-12*g-13*b) (L+a-g+2*b) (h-a) (n-b)) :
    Mix r x L h n g := by
  obtain ⟨s1,s2,s3,s4⟩:=f
  have m0:=single (forget t)
  have m1:=attach (h:=h-a) (n:=n-b) (c:=0) hr s4 (by apply eqMix m0 <;> omega)
  have m2:=prepend (h:=h-a) (n:=n-b) (g:=g-c) s3 (by apply eqMix m1 <;> omega)
  have m3:=attach hr s2 m2
  have m4:=prepend (h:=h-a) (n:=n) (g:=g) s1 (by apply eqMix m3 <;> omega)
  apply eqMix m4 <;> omega

theorem mix_iff (hr : 16≤r) : Mix r x L h n g ↔ scheme r x L h n g := by
  refine ⟨splitMix,?_⟩
  rintro (⟨rfl,s⟩|⟨a,b,c,p,e⟩)
  · exact single ((span_iff hr).2 s)
  exact assemble hr (realize hr p) (enough hr e)

theorem normal (hr : 16≤r) (s : Mix r x L h n g) (pos : 0<g) :
    ∃ a b c, c<g ∧ phases r x L a b c g ∧
      Sorted r (x-13*a-12*g-13*b) (L+a-g+2*b) (h-a) (n-b) := by
  rcases splitMix s with ⟨e,_⟩|⟨a,b,c,p,e⟩
  · omega
  exact ⟨a,b,c,p.2.2.2.2.2.2.1,realize hr p,enough hr e⟩
end E612.Coral
