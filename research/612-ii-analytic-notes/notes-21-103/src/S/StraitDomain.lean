import StraitBest
namespace E612.Strait
set_option maxHeartbeats 3200000
variable {α : Type} {M : Mix α} {P Q : α → Prop} {f : α → Rat}

def Good (M : Mix α) (R : α → Prop) : Prop :=
  ∀ (P : α → Prop) (s : List (α → Rat)) (h : α → Rat), Flat M P → Linear M h →
    (∀ g ∈ s, Linear M g) →
    (∀ x, P x ∧ Fits s x ∧ R x → h x ≤ 0) →
    HasBest (fun x => P x ∧ Fits s x ∧ R x) h

def Shape (M : Mix α) (P : α → Prop) : Prop :=
  ∀ Q, Good M Q → Good M (fun x => P x ∧ Q x)

theorem init (M : Mix α) : Good M (fun _ => True) := by
  intro P s h a v t k
  simp only [and_true]
  exact bestFlat a v t (fun z i j => k z ⟨i,j,trivial⟩)

theorem top (M : Mix α) : Shape M (fun _ => True) := by
  intro Q t
  simpa only [true_and] using t

theorem weak (e : Linear M f) : Shape M (fun x => 0≤f x) := by
  intro Q t R s h a v u b
  have y : ∀ g ∈ f::s, Linear M g := by grind
  have d : ∀ x, Fits (f::s) x ↔ 0≤f x ∧ Fits s x := by intro x; unfold Fits; simp
  have c := t R (f::s) h a v y (by simp only [d]; grind)
  have eq : (fun x => R x ∧ Fits s x ∧ 0≤f x ∧ Q x) =
      fun x => R x ∧ Fits (f::s) x ∧ Q x := by funext x;apply propext;rw [d];grind
  rw [eq];exact c

theorem equal (e : Linear M f) : Shape M (fun x => f x=0) := by
  intro Q t R s h a v u b
  have c := t _ s h (zeroFlat a e) v u (by grind)
  have eq : (fun x => R x ∧ Fits s x ∧ f x=0 ∧ Q x) =
      fun x => (R x ∧ f x=0) ∧ Fits s x ∧ Q x := by funext x;apply propext;grind
  rw [eq];exact c

theorem both (e : Shape M P) (k : Shape M Q) : Shape M (fun x => P x ∧ Q x) := by
  intro R t
  simpa only [and_assoc] using e _ (k R t)

theorem alt (e : Shape M P) (k : Shape M Q) : Shape M (fun x => P x ∨ Q x) := by
  intro R t A s h a v u b
  have c := e R t A s h a v u (by grind)
  have d := k R t A s h a v u (by grind)
  have eq : (fun x => A x ∧ Fits s x ∧ (P x ∨ Q x) ∧ R x) =
     fun x => (A x ∧ Fits s x ∧ P x ∧ R x) ∨ (A x ∧ Fits s x ∧ Q x ∧ R x) :=
       by funext x;apply propext;grind
  rw [eq];exact either c d

theorem rule {b : Prop} (e : b → Shape M P) : Shape M (fun x => b → P x) := by
  by_cases h : b
  · simpa only [h,true_implies] using e h
  simpa only [h,false_implies] using top M

theorem every (n : Nat) (R : α → Nat → Prop)
    (e : ∀ i, i<n → Shape M (fun x => R x i)) :
    Shape M (fun x => ∀ i, i<n → R x i) := by
  induction n with
  | zero => simpa using top M
  | succ n ih =>
    have eq : (fun x => ∀ i, i<n+1 → R x i) = fun x => (∀ i, i<n → R x i) ∧ R x n := by
      funext x;apply propext;grind
    rw [eq]
    exact both (ih (fun i a => e i (by omega))) (e n (by omega))

theorem optimum {h : α → Rat} (e : Shape M P) (l : Linear M h)
    (v : ∀ x, P x → h x ≤ 0) : HasBest P h := by
  have c := e _ (init M) (fun _ => True) [] h (by unfold Flat; simp) l (by simp)
    (by intro x z;exact v x z.2.2.1)
  simpa [Fits] using c
end E612.Strait
