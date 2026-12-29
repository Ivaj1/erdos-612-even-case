import CoralWeave
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def six (h n g a b c : Int) :=
  run 13 a ++ run 14 c ++ run 12 b ++ run 14 (g-c) ++ run 13 (h-a) ++ run 12 (n-b)

theorem thread (hr : 16≤r) (s : phases r x L a b c g)
    (t : Sorted r (x-13*a-12*g-13*b) (L+a-g+2*b) (h-a) (n-b))
    (e : x+13*L≤26*r) :
    Weave r x L (x-13*h-13*n-12*g) (L+h+2*n-g) (six h n g a b c) := by
  obtain ⟨s1,s2,s3,s4⟩:=s
  have t1:=spanOrder hr s1 e
  simp only [Int.mul_zero,Int.sub_zero,Int.add_zero] at t1
  have t2:=sew t1 (turns hr s2 (edgeEnd t1).1)
  have t3:=sew t2 (spanOrder hr s3 (edgeEnd t2).1)
  simp only [Int.mul_zero,Int.sub_zero,Int.add_zero] at t3
  have t4:=sew t3 (turns hr s4 (edgeEnd t3).1)
  have :=(edgeEnd t4).1
  have t5:=ordered t (by omega)
  rw [show x-13*a-12*g-13*b=x-13*a-12*c-13*b-12*(g-c) by omega,
      show L+a-g+2*b=L+a-c+2*b-(g-c) by omega] at t5
  apply eqWeave (sew t4 t5) <;> try omega
  simp [six,show run 12 0=[] by rfl,show run 13 0=[] by rfl]

theorem fit (hr : 16≤r) (s : Mix r x L h n g) (e : x+13*L≤26*r) :
    ∃ a b c, 0≤a ∧ a≤h ∧ 0≤b ∧ b≤n ∧ 0≤c ∧ c≤g ∧
    Weave r x L (x-13*h-13*n-12*g) (L+h+2*n-g) (six h n g a b c) := by
  rcases splitMix s with ⟨rfl,v⟩|⟨a,b,c,p,u⟩
  · have :=v.2.2
    exact ⟨0,0,0,by omega,by omega,by omega,by omega,by omega,by omega,
      by simpa [six,run] using ordered (enough hr v) e⟩
  have :=p.2.2.2
  have :=u.2.2
  exact ⟨a,b,c,by omega,by omega,by omega,by omega,by omega,by omega,
    thread hr (realize hr p) (enough hr u) e⟩

theorem boundary {l : List Int} (v : Weave r x L A B (p::l)) (j : near r L X 1 u) :
    ∃ i, HalfCore.Contact r X L x u 1 p i := by
  cases v with
  | node _ _ _ _ f _ _ => exact (singleEdge j).mpr f

theorem joinRight {l : List Int} (v : Weave r x L A B (p::l)) (j : A≤(2*r-B)*u) :
    ∃ Y q i, HalfCore.Contact r Y B A q 1 u i := by
  suffices hh : ∀ {l : List Int} {x L : Int}, Weave r x L A B l → l≠[] →
      ∃ Y q i, HalfCore.Contact r Y B A q 1 u i from hh v (by simp)
  clear v
  intro l x L t
  induction t with
  | stop _ _ => exact fun g => False.elim (g rfl)
  | @node x L y z R p q A B l s f d e u1 cc tail ih =>
    intro _
    by_cases h : l=[]
    · subst l
      cases tail
      exact ⟨y,q,(singleEdge cc.2.2).mpr j⟩
    exact ih j h
end E612.Coral
