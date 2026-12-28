import LocalFlow
/-! Exact endpoint flux for an arbitrary interval of the physical word. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r d M : Int} {a u b g v W : Seq} {i j k n : Nat}

theorem chosenApart (s : Account r d M a u b g v W) (e : chosen b u j) :
    ¬chosen b u (j+2) := by
  intro f
  have a := adjacent s.toLine j
  have c := adjacent s.toLine (j+1)
  have d := adjacent s.toLine (j+2)
  have t := adjacent s.toLine (j+3)
  have h := e.1; have h' := f.1
  simp only [Nat.add_assoc,Nat.reduceAdd] at c d t h'
  have m := path s (i:=j) (k:=2) (by
    intro z hz; rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl
    · exact a.2 h
    · exact c.1 h
    · exact t.1 h') (by
    intro z hz; rcases (show z=0 ∨ z=1 by omega) with rfl|rfl
    · exact h
    · exact h')
  exact apart m.toChain (i:=0) (by decide) e.2 f.2

noncomputable def lower (b u : Seq) (j : Nat) := if chosen b u j then b j else 0
noncomputable def upper (b u : Seq) (j : Nat) := if chosen b u j then b (j+2) else 0
noncomputable def raw (M : Int) (b u : Seq) (j : Nat) :=
  if free b u j then -(2*M*b (j+2)) else 0
noncomputable def gross (M : Int) (b u : Seq) (j : Nat) :=
  2*M*(lower b u (j+1)-upper b u j)

theorem isolate (s : Account r d M a u b g v W) (j : Nat) :
    2*M*v (j+3)+raw M b u (j+1) =
    dues u b j*g (j+3)+gross M b u (j+2)-gross M b u (j+1) := by
  have hi := s.high (j+2)
  have lo := s.low (j+3)
  have y := s.prod (j+3)
  have h := adjacent s.toLine (j+2)
  have t := adjacent s.toLine (j+3)
  have f := chosenApart s (j:=j+1)
  unfold raw free dues ordinary gross lower upper
  unfold chosen at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  by_cases pos : 0<b (j+3)
  · have l := h.2 pos; have v := t.1 pos
    have w := hi pos
    by_cases e : u (j+2)+u (j+4)≤u (j+3)
    · simp only [pos,e,true_and,ite_true,not_true_eq_false,ite_false] at *
      rw [w]
      split <;> grind
    grind
  have l := lo (by omega)
  rw [l]
  grind

noncomputable def oriented (M : Int) (u b g : Seq) (j : Nat) :=
  raw M b u (j+4)-flow u b j*g (j+5)-
    (dues u b (j+4)-flow u b (j+2))*g (j+7)

noncomputable def flux (M : Int) (u b g : Seq) (j : Nat) :=
  gross M b u (j+4)-dues u b (j+3)*g (j+6)+
    flow u b j*g (j+5)+flow u b (j+1)*g (j+6)

theorem divergence (s : Account r d M a u b g v W) (j : Nat) :
    2*M*v (j+6)+oriented M u b g j=flux M u b g (j+1)-flux M u b g j := by
  have t := isolate s (j+3)
  unfold oriented flux
  simp only [Nat.add_assoc,Nat.reduceAdd] at t ⊢
  grind

theorem retained (s : Account r d M a u b g v W) (j : Nat) :
    keep u b g (j+4)≤oriented M u b g j := by
  have ⟨l,p,x⟩ := fits s j
  have ⟨e,_,y⟩ := fits s (j+2)
  have c := recurrence s j
  unfold excess at c
  have h := duesBounds s (j+2)
  have f := duesBounds s (j+4)
  have w := s.prod (j+6)
  simp only [Nat.add_assoc,Nat.reduceAdd] at y h f
  have k : 0≤dues u b (j+4)-flow u b (j+2) := by omega
  have a : flow u b j+(dues u b (j+4)-flow u b (j+2))≤pot u b (j+4) := by omega
  unfold keep oriented raw
  by_cases z : free b u (j+4)
  · unfold pot at a
    rw [ite_eq_left z] at a
    rw [ite_eq_left z,ite_eq_left z]
    simp only [Nat.add_assoc,Nat.reduceAdd] at a ⊢
    have := billCovers (x:=g (j+5)) (y:=g (j+7)) l k
      (show flow u b j≤2*u (j+5) by omega)
      (show dues u b (j+4)-flow u b (j+2)≤2*u (j+7) by omega) a
    grind
  unfold pot at a
  rw [ite_eq_right z] at a
  rw [ite_eq_right z,ite_eq_right z,show flow u b j=0 by omega,
    show dues u b (j+4)-flow u b (j+2)=0 by omega]
  simp

theorem fluxInterval (s : Account r d M a u b g v W) (j n : Nat) :
    2*M*total v (j+6) n+total (oriented M u b g) j n =
      flux M u b g (j+n)-flux M u b g j := by
  induction n generalizing j with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,show j+6+1=j+1+6 by omega,show j+(n+1)=j+1+n by omega]
    have := ih (j+1)
    have := divergence s j
    grind
end E612.Discharge
