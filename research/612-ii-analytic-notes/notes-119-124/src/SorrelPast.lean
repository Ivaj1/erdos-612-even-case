import SorrelAhead
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

inductive Past (T r : Int) (n : Nat) (a u : Harbor.Seq) : Nat → Prop
 | now (i j : Nat) (eq : i%n=(j+3)%n) (e : doubleCut T r a j) (d : low T r u j) :
       Past T r n a u i
 | later (i j : Nat) (eq : i%n=(j+3)%n) (e : doubleCut T r a j) (d : Past T r n a u j) :
       Past T r n a u i

theorem shift {i j : Nat} (b : Past T r n a u i) (e : j%n=i%n) :
    Past T r n a u j := by
  cases b with
  | now i k h d p => exact .now _ k (e.trans h) d p
  | later i k h d p => exact .later _ k (e.trans h) d p

theorem repeatPast (T r : Int) (n : Nat) (a u : Harbor.Seq) : Period n (Past T r n a u) := by
  intro i;apply propext;constructor
  · intro b;exact shift b (by simp)
  intro b;exact shift b (by simp)

theorem orbit {α : Type} {f : Nat → α} (p : Period n f) (i : Nat) : f (i%n)=f i := by
  have h (k : Nat) : f (i%n+n*k)=f (i%n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,p,ih]
  have :=h (i/n)
  rw [Nat.mod_add_div] at this
  exact this.symm

theorem past (pos : 0<n) (pa : Period n a) (pu : Period n u) (i : Nat) :
    Past T r n a u (i+3) ↔ doubleCut T r a i ∧ (low T r u i ∨ Past T r n a u i) := by
  have p (j k : Nat) : a (j+n+k)=a (j+k) := by rw [show j+n+k=j+k+n by omega,pa]
  have q (j k : Nat) : u (j+n+k)=u (j+k) := by rw [show j+n+k=j+k+n by omega,pu]
  have m : Period n (fun j=>doubleCut T r a j ∧ (low T r u j ∨ Past T r n a u j)) := by
    intro j
    simp only [doubleCut,mark,low,repeatPast T r n a u j]
    rw [show j+n+3+1=j+n+4 by omega,p,p,pa,p,q,q,q]
  have f (j : Nat) (e : (i+3)%n=(j+3)%n)
      (h : doubleCut T r a j ∧ (low T r u j ∨ Past T r n a u j)) :
      doubleCut T r a i ∧ (low T r u i ∨ Past T r n a u i) := by
    have b : i%n=j%n := by
      have k:=congrArg (fun x=> (x+(3*n-3)%n)%n) e
      have l (x : Nat) : ((x+3)%n+(3*n-3)%n)%n=x%n := by
        rw [←Nat.add_mod,show x+3+(3*n-3)=x+n+n+n by omega];simp
      rw [l,l] at k;exact k
    have s:=orbit m i
    rw [b,orbit m j] at s
    exact Eq.mp s h
  constructor
  · intro h
    cases h with
    | now _ j e d h => exact f j e ⟨d,.inl h⟩
    | later _ j e d h => exact f j e ⟨d,.inr h⟩
  rintro ⟨e,d|d⟩
  · exact .now _ i rfl e d
  exact .later _ i rfl e d
end E612.Sorrel
