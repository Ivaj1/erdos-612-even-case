import Odd.HexClaim

/-! Local statements about the exploratory sector LP. These lemmas do not
assert the existence of a finite-rank certificate from LP feasibility. -/
namespace E612.Odd.Hex.Sector
open Finset

noncomputable def part (P : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  if z < x ∧ x < y then P x y z else 0

noncomputable def extend (P : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  part P x y z + part P y z x + part P z x y -
  part P y x z - part P x z y - part P z y x

variable {P : ℝ → ℝ → ℝ → ℝ} {x y z : ℝ}

theorem rotate (P : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    extend P x y z = extend P y z x := by unfold extend; ring

theorem reflect (P : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    extend P y x z = -extend P x y z := by unfold extend; ring

theorem sector (hx : z ≤ x) (hy : x ≤ y)
    (boundary : x=y ∨ x=z → P x y z=0) : extend P x y z = P x y z := by
  have xy := hx.trans hy
  simp only [extend,part,not_lt.mpr hx,not_lt.mpr hy,not_lt.mpr xy,
    and_false,false_and,ite_false,add_zero,sub_zero]
  split
  · rfl
  next h =>
    apply (boundary _).symm
    by_contra! q
    exact h ⟨lt_of_le_of_ne hx (Ne.symm q.2),lt_of_le_of_ne hy q.1⟩

/-- S=(P_y,-P_x,P_x-P_y) for z=3t-x-y. Negating P after swapping
the first two coordinates exchanges the first two components. -/
def slopes (a b : ℝ) := (b,-a,a-b)
theorem reflected_slopes (a b : ℝ) :
    slopes (-b) (-a) = (-a,b,a-b) := by unfold slopes;ext <;> ring

theorem cycled_slopes (a b : ℝ) :
    slopes (b-a) (-a) = (-a,a-b,b) := by unfold slopes;ext <;> ring

/-- Reflect a directed edge. Each label A is replaced by its target
cost L minus A. The legality inequality uses the same two widths. -/
theorem reverse {a b c d : ℝ} (step : b-a ≤ d) : (c-a)-(d-b) ≤ c := by
  linarith

variable {U : ℕ}

/-- The suffix minimum preserves every edge when the set of eligible
predecessors is upward closed. This also applies after reflection. -/
theorem monotone_labels {α : Type} (A L : α → Fin U → ℝ)
    (E : α → Fin U → α → Fin U → Prop)
    (closed : ∀ x i y j i', E x i y j → i ≤ i' → E x i' y j)
    (step : ∀ x i y j, E x i y j → A y j-A x i ≤ L y j) :
    ∃ B : α → Fin U → ℝ, (∀ x, Monotone (B x)) ∧
      ∀ x i y j, E x i y j → B y j-B x i ≤ L y j := by
  have pick (x : α) (i : Fin U) :
      ∃ k, i ≤ k ∧ ∀ j, i ≤ j → A x k ≤ A x j := by
    obtain ⟨k,hk,h⟩ := exists_min_image (Ici i) (A x) ⟨i,mem_Ici.mpr le_rfl⟩
    exact ⟨k,mem_Ici.mp hk,fun j hj => h j (mem_Ici.mpr hj)⟩
  choose k hk least using pick
  refine ⟨fun x i => A x (k x i),?_,?_⟩
  · intro x i j hij
    exact least x i _ (hij.trans (hk x j))
  intro x i y j e
  exact le_trans (sub_le_sub (least y j j le_rfl) le_rfl)
    (step x _ y j (closed x i y j _ e (hk x i)))

/-- Discontinuous gauges are invisible to the local LP. Even cost one with
equal labels within each of two cells need not pay a cross-cell transition. -/
theorem jump : ∃ a b : ℤ, a-a ≤ 1 ∧ b-b ≤ 1 ∧ ¬b-a ≤ 1 :=
  ⟨0,2,by decide⟩

/-- Arithmetic regression. (12,6) is legal only at the first vertex. -/
theorem tangent :
    8*6+8*12 = 2*12*6 ∧ 12*6+12*12 = 3*12*6 ∧ 0*6+24*12 = 4*12*6 ∧
    2*11*6 < 8*6+8*11 ∧ 2*11*6 < 12*6+12*11 ∧ 2*11*6 < 0*6+24*11 := by decide

theorem pole (c u w : ℕ) (hw : 0 < w) :
    c*w+2*w*u ≤ 2*u*w ↔ c=0 := by
  rw [mul_right_comm 2]
  constructor
  · intro h
    by_contra! hc
    have := Nat.mul_pos (Nat.pos_of_ne_zero hc) hw
    omega
  rintro rfl
  simp

end E612.Odd.Hex.Sector
