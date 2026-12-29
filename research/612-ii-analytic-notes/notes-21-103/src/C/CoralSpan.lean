import CoralGate
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

inductive Span (r : Int) : Int → Int → Int → Int → Prop where
| stop {x L : Int} (ok : sector r x L) (lo : 1≤L) (hi : L≤x) : Span r x L 0 0
| move {x L u a b : Int} (v : valid r x L u) (f : u=0 ∨ u=1)
    (tail : Span r (x-13) (L+2-u) a b) : Span r x L (a+u) (b+1-u)

def region (r x L a b : Int) : Prop :=
  sector r x L ∧ 1≤L ∧ 0≤a ∧ 0≤b ∧ 14*a+15*b≤x-L ∧
  (0<a+b → gate r x L 1 ∧ 13*L+26*a+39*b≤x+r+8) ∧
  (0<b → gate r (x-13*a) (L+a) 0)

theorem required (s : Span r x L a b) : region r x L a b := by
  induction s with
  | stop ok lo hi => exact ⟨ok,lo,by omega⟩
  | @move x L u a b v f tail ih =>
    obtain ⟨p,h,l,i,d,hf,g⟩:=ih
    obtain ⟨ok,lo,_,ge,last⟩:=limits v f
    have :=front v.1.hr lo ge f
    refine ⟨ok,lo,by omega,by omega,by omega,fun _ => ⟨this,?_⟩,?_⟩
    · by_cases c : 0<a+b
      · have :=(hf c).2;omega
      omega
    intro sb
    rcases f with rfl|rfl
    · apply gateMove ge <;> omega
    apply gateMove (g (by omega)) <;> omega

inductive Sorted (r : Int) : Int → Int → Int → Int → Prop where
| stop {x L : Int} (ok : sector r x L) (lo : 1≤L) (hi : L≤x) : Sorted r x L 0 0
| first {x L a b : Int} (v : valid r x L 1)
    (tail : Sorted r (x-13) (L+2-1) a b) : Sorted r x L (a+1) b
| last {x L b : Int} (v : valid r x L 0)
    (tail : Sorted r (x-13) (L+2-0) 0 b) : Sorted r x L 0 (b+1)

theorem forget (s : Sorted r x L a b) : Span r x L a b := by
  induction s with
  | stop ok lo hi => exact .stop ok lo hi
  | first v s ih => simpa using Span.move v (.inr rfl) ih
  | last v s ih => simpa using Span.move v (.inl rfl) ih

theorem enough (hr : 16≤r) (g : region r x L a b) : Sorted r x L a b := by
  have aux (n : Nat) (x L a b : Int) (e : a+b=n) (g : region r x L a b) : Sorted r x L a b := by
    induction n generalizing x L a b with
    | zero =>
      obtain ⟨s,h,l,f,i,_⟩:=g
      rw [show a=0 by omega,show b=0 by omega]
      exact .stop s h (by omega)
    | succ n ih =>
      obtain ⟨s,h,l,f,i,c,j⟩:=g
      obtain ⟨enter,last⟩:=c (by omega)
      by_cases d : 0<a
      · have v:=grant hr (x:=x) (L:=L) (u:=1) ⟨s,h,by omega,enter,by omega⟩ (.inr rfl)
        rw [show a=a-1+1 by omega]
        apply Sorted.first v
        apply ih _ _ _ _ (by omega)
        refine ⟨v.1.finish,by omega,by omega,by omega,by omega,
          fun _ => ⟨gateMove enter (by omega) (by omega),by omega⟩,?_⟩
        intro u
        apply gateMove (j u) <;> omega
      have z : a=0 := by omega
      subst a
      have e0:=j (by omega)
      have v:=grant hr (x:=x) (L:=L) (u:=0) ⟨s,h,by omega,by apply gateMove e0 <;> omega,by omega⟩ (.inl rfl)
      rw [show b=b-1+1 by omega]
      apply Sorted.last v
      apply ih _ _ _ _ (by omega)
      refine ⟨v.1.finish,by omega,by omega,by omega,by omega,
        fun _ => ⟨gateMove enter (by omega) (by omega),by omega⟩,?_⟩
      intro u
      apply gateMove e0 <;> omega
  have :=g.2.2
  exact aux (a+b).toNat _ _ _ _ (by omega) g

theorem span_iff (hr : 16≤r) : Span r x L a b ↔ region r x L a b :=
  ⟨required,fun g => forget (enough hr g)⟩

theorem sortSpan (hr : 16≤r) (s : Span r x L a b) : Sorted r x L a b :=
  enough hr (required s)
end E612.Coral
