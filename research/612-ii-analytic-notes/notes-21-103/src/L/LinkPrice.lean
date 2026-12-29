import LinkEnd
namespace E612.Link
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {n i k : Nat} {M : Nat → Prop} {F C V W : Nat → Rat}


def Feasible (M : Nat → Prop) (C V W F : Nat → Rat) : Prop := ∀ i,
  (edge M i → F i-F (i+3)≤C i) ∧
  (M i → ¬M (i+3) → F i≤V i) ∧ (¬M i → M (i+3) → -W (i+3)≤F (i+3))

noncomputable def avg (M : Nat → Prop) (C V : Nat → Rat) (n i : Nat) :=
  total M C V n i / (n:Rat)

theorem make (m : Period n M) (c : Period n C) (v : Period n V)
    (pos : 0<n) (h : Bal n M C V W) :
    Period n (avg M C V n) ∧ Feasible M C V W (avg M C V n) := by
  have pn : 0<(n:Rat) := by
    have := Harbor.pos (p:=(n:Int)) (by omega)
    grind
  have eq (j : Nat) : avg M C V n j*(n:Rat)=total M C V n j :=
    Rat.div_mul_cancel (by grind)
  constructor
  · intro i
    have t (j : Nat) := shift m c v i (n+j)
    unfold avg total;simp only [t]
  intro i
  have := eq i
  have := eq (i+3)
  refine ⟨?_,?_,?_⟩
  · intro e
    have := compare m c v h e
    apply Rat.le_of_mul_le_mul_left (c:=(n:Rat)) _ pn;grind
  · intro l r
    have := outside (C:=C) (V:=V) pos (show ¬edge M i by unfold edge;grind)
    apply Rat.le_of_mul_le_mul_left (c:=(n:Rat)) _ pn;grind
  intro l r
  have t : sum n (fun _ => -W (i+3))≤total M C V n (i+3) := le n (entry m pos h l r)
  rw [const] at t
  apply Rat.le_of_mul_le_mul_left (c:=(n:Rat)) _ pn;grind

theorem along (h : Feasible M C V W F) (s : segment M i k) :
    F i-F (i+3*k) ≤ charge C i k := by
  induction k generalizing i with
  | zero => rw [charge];grind
  | succ k ih =>
    have := ih (tail s).2
    have := (h i).1 (tail s).1
    rw [charge,show i+3*(k+1)=i+3+3*k by omega];grind

theorem needed (fp : Period n F) (h : Feasible M C V W F) : Bal n M C V W := by
  constructor
  · intro i v
    have := along h v
    rw [show i+3*n=i+n+n+n by omega,fp,fp,fp] at this;grind
  intro i k hk l r s t
  have := along h s
  have := (h i).2.2 l r
  have := (h (i+3+3*k)).2.1 (reached s r)
    (by rw [show i+3+3*k+3=i+6+3*k by omega];exact t)
  grind

theorem iffPrice (m : Period n M) (c : Period n C) (v : Period n V) (pos : 0<n) :
    Bal n M C V W ↔ ∃ F, Period n F ∧ Feasible M C V W F := by
  constructor
  · intro h;exact ⟨_,make m c v pos h⟩
  rintro ⟨F,fp,h⟩;exact needed fp h
end E612.Link
