import MyrtleAudit
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
open E612.Cycle
open scoped Classical
variable {a u : Harbor.Seq} {n : Nat}

def doubleCut (r : Int) (a : Harbor.Seq) (i : Nat) :=
  mark 8 r a i ∧ mark 8 r a (i+3)
def low (u : Harbor.Seq) (i : Nat) :=
  u (i+1)+u (i+2)+u (i+3)≤24

inductive Ahead (r : Int) (a u : Harbor.Seq) : Nat → Prop
 | now (i : Nat) (e : doubleCut r a i) (d : low u i) : Ahead r a u i
 | later (i : Nat) (e : doubleCut r a i) (d : Ahead r a u (i+3)) : Ahead r a u i

theorem recurrence (r : Int) (a u : Harbor.Seq) (i : Nat) :
    Ahead r a u i ↔ doubleCut r a i ∧ (low u i ∨ Ahead r a u (i+3)) := by
  constructor
  · intro h
    cases h with
    | now i e d => exact ⟨e,.inl d⟩
    | later i e d => exact ⟨e,.inr d⟩
  rintro ⟨e,d|d⟩
  · exact .now i e d
  exact .later i e d

theorem repeatAhead (r : Int) (pa : Period n a) (pu : Period n u) :
    Period n (Ahead r a u) := by
  have p (i k : Nat) : a (i+n+k)=a (i+k) := by rw [show i+n+k=i+k+n by omega,pa]
  have q (i k : Nat) : u (i+n+k)=u (i+k) := by rw [show i+n+k=i+k+n by omega,pu]
  have e (i : Nat) : doubleCut r a (i+n)=doubleCut r a i := by
    unfold doubleCut mark
    rw [show i+n+3+1=i+n+4 by omega,p,p,pa,p]
  have d (i : Nat) : low u (i+n)=low u i := by unfold low;rw [q,q,q]
  have forth (i : Nat) (b : Ahead r a u i) : Ahead r a u (i+n) := by
    induction b with
    | now i l v => exact .now _ (by rw [e];exact l) (by rw [d];exact v)
    | later i l v ih =>
      exact .later _ (by rw [e];exact l) (by rw [show i+n+3=i+3+n by omega];exact ih)
  have back' (j : Nat) (b : Ahead r a u j) : ∀ i,j=i+n → Ahead r a u i := by
    induction b with
    | now j l v =>
      intro i hj;subst j;rw [e] at l;rw [d] at v;exact .now i l v
    | later j l v ih =>
      intro i hj;subst j;rw [e] at l;exact .later i l (ih (i+3) (by omega))
  intro i
  exact propext ⟨fun h=>back' _ h i rfl,forth i⟩

def turn (r : Int) (a u : Harbor.Seq) (i : Nat) :=
  Ahead r a u i ∧ ¬Ahead r a u (i+3)
def risky (r : Int) (a u : Harbor.Seq) (i : Nat) :=
  doubleCut r a i ∧ special r a u i
noncomputable def flag (s : Nat → Prop) (i : Nat) : Rat := if s i then 1 else 0
noncomputable def drift (r : Int) (a u : Harbor.Seq) (i : Nat) : Rat :=
  if mark 8 r a i then
    if Ahead r a u i then (extra r (a (i+1)) (a i) : Rat)/277200000
    else -(extra r (a i) (a (i+1)) : Rat)/277200000
  else 0

theorem periodic (r : Int) (pa : Period n a) (pu : Period n u) :
    Period n (drift r a u) := by
  intro i
  have m : mark 8 r a (i+n)=mark 8 r a i := by
    unfold mark;rw [show i+n+1=i+1+n by omega,pa,pa]
  unfold drift
  rw [m,repeatAhead r pa pu i,show i+n+1=i+1+n by omega,pa,pa]
end E612.Myrtle
