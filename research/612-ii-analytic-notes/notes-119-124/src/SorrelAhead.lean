import SorrelGate
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

def doubleCut (T r : Int) (a : Harbor.Seq) (i : Nat) :=
  mark T r a i ∧ mark T r a (i+3)
def threshold (r : Int) := if r=16 then (1:Int) else 0
def low (T r : Int) (u : Harbor.Seq) (i : Nat) :=
  u (i+1)+u (i+2)+u (i+3)≤3*T+threshold r

inductive Ahead (T r : Int) (a u : Harbor.Seq) : Nat → Prop
 | now (i : Nat) (e : doubleCut T r a i) (d : low T r u i) : Ahead T r a u i
 | later (i : Nat) (e : doubleCut T r a i) (d : Ahead T r a u (i+3)) : Ahead T r a u i

theorem recurrence (T r : Int) (a u : Harbor.Seq) (i : Nat) :
    Ahead T r a u i ↔ doubleCut T r a i ∧ (low T r u i ∨ Ahead T r a u (i+3)) := by
  constructor
  · intro h
    cases h with
    | now i e d => exact ⟨e,.inl d⟩
    | later i e d => exact ⟨e,.inr d⟩
  rintro ⟨e,d|d⟩
  · exact .now i e d
  exact .later i e d

theorem repeatAhead (T r : Int) (pa : Period n a) (pu : Period n u) :
    Period n (Ahead T r a u) := by
  have p (i k : Nat) : a (i+n+k)=a (i+k) := by rw [show i+n+k=i+k+n by omega,pa]
  have q (i k : Nat) : u (i+n+k)=u (i+k) := by rw [show i+n+k=i+k+n by omega,pu]
  have e (i : Nat) : doubleCut T r a (i+n)=doubleCut T r a i := by
    unfold doubleCut mark
    rw [show i+n+3+1=i+n+4 by omega,p,p,pa,p]
  have d (i : Nat) : low T r u (i+n)=low T r u i := by unfold low;rw [q,q,q]
  have forth (i : Nat) (b : Ahead T r a u i) : Ahead T r a u (i+n) := by
    induction b with
    | now i l v => exact .now _ (by rw [e];exact l) (by rw [d];exact v)
    | later i l v ih =>
      exact .later _ (by rw [e];exact l) (by rw [show i+n+3=i+3+n by omega];exact ih)
  have back' (j : Nat) (b : Ahead T r a u j) : ∀ i,j=i+n → Ahead T r a u i := by
    induction b with
    | now j l v =>
      intro i hj;subst j;rw [e] at l;rw [d] at v;exact .now i l v
    | later j l v ih =>
      intro i hj;subst j;rw [e] at l;exact .later i l (ih (i+3) (by omega))
  intro i
  exact propext ⟨fun h=>back' _ h i rfl,forth i⟩

def closed (T r : Int) (a : Harbor.Seq) (i : Nat) :=
  ∀k : Nat, mark T r a (i+3*k)

theorem ring (T r : Int) (pa : Period n a) (i : Nat) :
    closed T r a (i+n)=closed T r a i := by
  have m (j : Nat) : mark T r a (j+n)=mark T r a j := by
    unfold mark;rw [show j+n+1=j+1+n by omega,pa,pa]
  exact propext ⟨fun h k=>by rw [←m,show i+3*k+n=i+n+3*k by omega];exact h k,
    fun h k=>by rw [show i+n+3*k=i+3*k+n by omega,m];exact h k⟩

theorem ringStep (T r : Int) (pos : 0<n) (pa : Period n a) (i : Nat) :
    closed T r a (i+3)=closed T r a i := by
  apply propext
  constructor
  · intro h k
    by_cases v : k=0
    · have b:=h (n-1)
      rw [show i+3+3*(n-1)=i+n+n+n by omega] at b
      have m (j : Nat) : mark T r a (j+n)=mark T r a j := by
        unfold mark;rw [show j+n+1=j+1+n by omega,pa,pa]
      rw [m,m,m] at b;rw [show i+3*k=i by omega];exact b
    rw [show i+3*k=i+3+3*(k-1) by omega];exact h _
  intro h k
  rw [show i+3+3*k=i+3*(k+1) by omega];exact h _
end E612.Sorrel
