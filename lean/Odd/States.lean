import E612full

/-! Exact finite test for the fixed-degree problem.
The active positions of each layer are a subset of a common finite set.
The back count records a lower bound on the number of neighbours in the
preceding layer. Truncation at d loses no information needed for degrees.
-/
namespace E612.Odd
open Finset

/-- EPPT, page 79, (ii), with r and the exact minimum degree fixed. -/
def Claim (r d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.Connected → H.CliqueFree (2*r+1) → H.minDegree = d →
    (H.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C

/-- The equivalent coefficient for d = t(3r−1). -/
theorem factor {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (n : ℕ) :
    (3*(r:ℝ)-1)/r * (n / ((t*(3*r-1) : ℕ) : ℝ)) = (n:ℝ) / (↑(r*t : ℕ) : ℝ) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (r:ℝ) ≠ 0 := by linarith
  have h₂ : 3*(r:ℝ)-1 ≠ 0 := by linarith
  push_cast [Nat.cast_sub (show 1 ≤ 3*r by omega)]
  field_simp

abbrev Mat (W : ℕ) := Fin W → Fin W → Bool
abbrev State (W d : ℕ) := Finset (Fin W) × Mat W × (Fin W → Fin (d+1))

variable {W d k p : ℕ}
namespace State
def cells (a : State W d) := a.1
def size (a : State W d) := a.cells.card
def back (a : State W d) (i : Fin W) : ℕ := (a.2.2 i).val
def inner (a : State W d) (i j : Fin W) : Prop :=
  i ≠ j ∧ a.2.1 i j = true ∧ a.2.1 j i = true
instance (a : State W d) (i j : Fin W) : Decidable (a.inner i j) := by
  unfold inner; infer_instance
theorem flip {a : State W d} {i j : Fin W} (h : a.inner i j) : a.inner j i :=
  ⟨Ne.symm h.1,h.2.2,h.2.1⟩

def inside (a : State W d) (i : Fin W) := a.cells.filter (a.inner i)
def incoming (a : State W d) (X : Mat W) (j : Fin W) :=
  a.cells.filter (fun i => X i j = true)
def outgoing (b : State W d) (X : Mat W) (i : Fin W) :=
  b.cells.filter (fun j => X i j = true)

def complete (a : State W d) (s : Finset (Fin W)) : Prop :=
  s ⊆ a.cells ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a.inner i j
instance (a : State W d) (s : Finset (Fin W)) : Decidable (a.complete s) := by
  unfold complete; infer_instance
theorem empty (a : State W d) : a.complete ∅ := by simp [complete]
end State

/-- A pair of consecutive layers, including the choice of cross edges.
The check is exact on all cliques in their union. -/
def Link (k : ℕ) (a b : State W d) (X : Mat W) : Prop :=
  0 < a.size ∧ 0 < b.size ∧
  (∀ i ∈ a.cells, d ≤ a.back i + (a.inside i).card + (b.outgoing X i).card) ∧
  (∀ j ∈ b.cells, 0 < (a.incoming X j).card ∧ b.back j ≤ (a.incoming X j).card) ∧
  (∀ s t, a.complete s → b.complete t → (∀ i ∈ s, ∀ j ∈ t, X i j = true) →
    s.card + t.card ≤ k)

def Step (k : ℕ) (a b : State W d) : Prop := ∃ X, Link k a b X

instance (k : ℕ) (a b : State W d) (X : Mat W) : Decidable (Link k a b X) := by
  unfold Link; infer_instance
instance (k : ℕ) (a b : State W d) : Decidable (Step k a b) := by
  unfold Step; infer_instance

/-- Allowance for joining any two nonempty layers with fewer than p vertices. -/
def budget (d p : ℕ) := d + p*d + p*d
def width (d p : ℕ) := budget d p + 2*p

def Pass (k d p : ℕ) : Prop :=
  ∃ f : State (width d p) d → Fin (budget d p + 1),
    ∀ a b, Step k a b → (f a).val + p ≤ a.size + (f b).val

set_option synthInstance.maxSize 1024 in
instance (k d p : ℕ) : Decidable (Pass k d p) := by
  unfold Pass; infer_instance

/-- An algorithm on natural numbers. All quantified objects in Pass are finite. -/
def classify (r t : ℕ) : Bool := decide (Pass (2*r) (t*(3*r-1)) (r*t))

/-- A walk charges the starting layer of each transition. -/
inductive Path (k : ℕ) : State W d → State W d → ℕ → ℕ → Prop
  | nil (a) : Path k a a 0 0
  | cons {a b c l n} : Step k a b → Path k b c l n → Path k a c (l+1) (a.size+n)

namespace Path
variable {a b c : State W d} {l n m z : ℕ}
theorem one (e : Step k a b) : Path k a b 1 a.size := cons e (.nil _)

theorem join (u : Path k a b l n) (v : Path k b c m z) : Path k a c (l+m) (n+z) := by
  induction u with
  | nil => simpa using v
  | cons e _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact cons e (ih v)

theorem power (u : Path k a a l n) (m : ℕ) : Path k a a (m*l) (m*n) := by
  induction m with
  | zero => simp; exact nil a
  | succ m ih => rw [Nat.succ_mul, Nat.succ_mul]; exact ih.join u

theorem last (u : Path k a b l n) :
    (l = 0 ∧ n = 0 ∧ a = b) ∨
    ∃ c i x, Path k a c i x ∧ Step k c b ∧ l = i+1 ∧ n = x+c.size := by
  induction u with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | @cons a b c l n e _ ih =>
    right
    rcases ih with ⟨rfl,rfl,rfl⟩|⟨f,i,x,w,v,rfl,rfl⟩
    · exact ⟨a,0,0,nil _,e,rfl,by omega⟩
    · exact ⟨f,i+1,a.size+x,cons e w,v,rfl,by omega⟩

theorem unpack (u : Path k a b l n) :
    ∃ (F : ℕ → State W d) (X : ℕ → Mat W),
      F 0 = a ∧ F l = b ∧ (∀ i < l, Link k (F i) (F (i+1)) (X i)) ∧
      (∑ i ∈ range l, (F i).size) = n := by
  induction u with
  | nil a => exact ⟨fun _ => a, fun _ _ _ => false, rfl,rfl,by simp,by simp⟩
  | @cons a b c l n e _ ih =>
    obtain ⟨F,X,h0,hL,hE,hN⟩ := ih
    obtain ⟨Y,hY⟩ := e
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => State W d) i a F), (fun i => Nat.casesOn (motive := fun _ => Mat W) i Y X), rfl,hL,?_,?_⟩
    · rintro (_|i) hi
      · change Link k a (F 0) Y; rwa [h0]
      · exact hE i (by omega)
    · rw [sum_range_succ']
      change (∑ i ∈ range l, (F i).size) + a.size = _
      omega
end Path

end E612.Odd
