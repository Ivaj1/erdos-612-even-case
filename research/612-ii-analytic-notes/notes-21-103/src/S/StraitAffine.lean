import Std
namespace E612.Strait
set_option maxHeartbeats 3200000
abbrev Mix (α : Type) := α → α → Rat → α
variable {α β : Type}

def HasBest (P : α → Prop) (h : α → Rat) : Prop :=
  (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → h y ≤ h x

theorem either {P Q : α → Prop} {h : α → Rat} (p : HasBest P h) (q : HasBest Q h) :
    HasBest (fun x => P x ∨ Q x) h := by
  intro t
  by_cases a : ∃ x, P x
  · obtain ⟨x, e, f⟩ := p a
    by_cases b : ∃ x, Q x
    · obtain ⟨y, j, k⟩ := q b
      by_cases d : h x ≤ h y
      · exact ⟨y,Or.inr j, fun v o => o.elim (fun w => Rat.le_trans (f v w) d) (k v)⟩
      exact ⟨x,Or.inl e, fun v o => o.elim (f v) (fun w => Rat.le_trans (k v w) (by grind))⟩
    exact ⟨x,Or.inl e, fun v o => o.elim (f v) (fun w => False.elim (b ⟨v,w⟩))⟩
  obtain ⟨y,j,k⟩ := q (by grind)
  exact ⟨y,Or.inr j, fun v o => o.elim (fun w => False.elim (a ⟨v,w⟩)) (k v)⟩

theorem union (s : List β) (P : β → α → Prop) (h : α → Rat)
    (b : ∀ i ∈ s, HasBest (P i) h) :
    HasBest (fun x => ∃ i ∈ s, P i x) h := by
  induction s with
  | nil => unfold HasBest; simp
  | cons i s ih =>
    have e : (fun x => ∃ j ∈ i::s, P j x) = (fun x => P i x ∨ ∃ j ∈ s, P j x) := by
      funext x;apply propext;simp
    rw [e]
    exact either (b i (by simp)) (ih (fun u k => b u (by simp [k])))

theorem finiteBest (s : List α) (h : α → Rat) (P : α → Prop) :
    HasBest (fun x => x ∈ s ∧ P x) h := by
  have e : (fun x => x ∈ s ∧ P x) = (fun x => ∃ i ∈ s, i=x ∧ P x) := by
    funext x;apply propext;grind
  rw [e]
  apply union
  intro i _
  unfold HasBest
  grind

def Linear (M : Mix α) (f : α → Rat) : Prop :=
  ∀ x y t, f (M x y t) = f x + t*(f y - f x)
def Flat (M : Mix α) (P : α → Prop) : Prop :=
  ∀ x y t, P x → P y → P (M x y t)
def Fits (s : List (α → Rat)) (x : α) : Prop := ∀ f ∈ s, 0 ≤ f x

theorem zeroFlat {M : Mix α} {P : α → Prop} {f : α → Rat}
    (p : Flat M P) (h : Linear M f) : Flat M (fun x => P x ∧ f x=0) := by
  intro x y t a b
  exact ⟨p x y t a.1 b.1,by rw [h,a.2,b.2];grind⟩

theorem through (a b : Rat) (h : b<a) (g : 0≤b) :
    1 ≤ a/(a-b) ∧ a+(a/(a-b))*(b-a)=0 := by
  have k := Rat.div_mul_cancel (a:=a) (b:=a-b) (by grind)
  constructor
  · by_cases e : 1 ≤ a/(a-b)
    · exact e
    have := Rat.mul_pos (show 0<1-a/(a-b) by grind) (show 0<a-b by grind)
    grind
  grind
end E612.Strait
