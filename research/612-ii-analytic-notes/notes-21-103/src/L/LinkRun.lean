import MatchWord
namespace E612.Link
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {n i k : Nat} {M : Nat → Prop} {F C V W : Nat → Rat}

def edge (M : Nat → Prop) (i : Nat) := M i ∧ M (i+3)
def segment (M : Nat → Prop) (i k : Nat) := ∀ j, j<k → edge M (i+3*j)
def charge (C : Nat → Rat) (i : Nat) : Nat → Rat
| 0 => 0
| k+1 => C i+charge C (i+3) k

noncomputable def run (M : Nat → Prop) (C V : Nat → Rat) (i : Nat) : Nat → Rat
| 0 => V i
| k+1 => if edge M i then C i+run M C V (i+3) k else V i

def Bal (n : Nat) (M : Nat → Prop) (C V W : Nat → Rat) : Prop :=
  (∀ i, segment M i n → 0≤charge C i n) ∧
  (∀ i k, k<n → ¬M i → M (i+3) → segment M (i+3) k → ¬M (i+6+3*k) →
    0≤W (i+3)+charge C (i+3) k+V (i+3+3*k))

theorem shift (m : Period n M) (c : Period n C) (v : Period n V) (i k : Nat) :
    run M C V (i+n) k=run M C V i k := by
  induction k generalizing i with
  | zero => rw [run,run,v]
  | succ k ih =>
    have e : edge M (i+n) = edge M i := by unfold edge;rw [show i+n+3=i+3+n by omega,m,m]
    rw [run,run,e,v,c,show i+n+3=i+3+n by omega,ih]

theorem tail (s : segment M i (k+1)) : edge M i ∧ segment M (i+3) k := by
  refine ⟨s 0 (by omega),?_⟩
  intro j l
  rw [show i+3+3*j=i+3*(j+1) by omega]
  exact s (j+1) (by omega)

theorem follow (s : segment M i k) (C V : Nat → Rat) (a : Nat) :
    run M C V i (k+a)=charge C i k+run M C V (i+3*k) a := by
  induction k generalizing i with
  | zero => simp only [charge,Nat.zero_add,Nat.mul_zero,Nat.add_zero];grind
  | succ k ih =>
    have b := tail s
    rw [show k+1+a=k+a+1 by omega,run,ite_eq_left b.1,ih b.2,charge,
        show i+3*(k+1)=i+3+3*k by omega];grind

theorem cutOff (s : ¬segment M i k) (C V : Nat → Rat) (a : Nat) :
    run M C V i (k+a)=run M C V i k := by
  induction k generalizing i with
  | zero => exact False.elim (s (by intro j h;omega))
  | succ k ih =>
    rw [show k+1+a=k+a+1 by omega,run,run.eq_2 (i:=i)]
    by_cases e : edge M i
    · have h : ¬segment M (i+3) k := by
        intro l
        apply s
        intro j t
        cases j with
        | zero => exact e
        | succ j =>
          rw [show i+3*(j+1)=i+3+3*j by omega]
          exact l j (by omega)
      rw [ih h]
    rw [ite_eq_right e,ite_eq_right e]

theorem stabilise (m : Period n M) (c : Period n C) (v : Period n V)
    (h : Bal n M C V W) (i : Nat) : run M C V i n ≤ run M C V i (n+n) := by
  by_cases s : segment M i n
  · rw [follow s C V n,show i+3*n=i+n+n+n by omega,shift m c v,shift m c v,shift m c v]
    have := h.1 i s;grind
  rw [cutOff s C V n];grind
end E612.Link
