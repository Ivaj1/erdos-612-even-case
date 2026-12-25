import Odd.TwoLoads

/-! A cubic number of states for fixed multiplier. There is one successor
per candidate letter. Even states without any representative predecessor
can be kept. The letter of two full classes dominates every such input. -/
namespace E612.Odd.Loads
open Finset Palette

abbrev State (d t : ℕ) := Letter d × Fin (d+1) × Fin (6*t+1)
variable {r t d k p : ℕ}

def state (k t : ℕ) (A B : Letter d) : State d t :=
  (B,⟨min d (base k B A), Nat.lt_succ_of_le (min_le_left _ _)⟩,
    ⟨min (6*t) (bump k B A), Nat.lt_succ_of_le (min_le_left _ _)⟩)

def enabled (k : ℕ) (x : State d t) (C : Letter d) :=
  enough k x.1 x.2.1 x.2.2 (min d (base k x.1 C)) (bump k x.1 C)
instance (x : State d t) (C : Letter d) : Decidable (enabled k x C) := by
  unfold enabled; infer_instance

def step (k : ℕ) (x y : State d t) :=
  y = state k t x.1 y.1 ∧ enabled k x y.1
instance (k : ℕ) : DecidableRel (@step d t k) := by
  intro x y; unfold step; infer_instance

theorem state_step (hr : 0 < r) (hd : d ≤ 3*r*t) (A B C : Letter d) :
    enabled (2*r) (state (2*r) t A B) C ↔ Legal (2*r) A B C := by
  unfold enabled state
  dsimp only
  rw [min_eq_right (bump_le hr hd A B)]
  exact enough_iff (by omega)

def guard (d : ℕ) : Letter d := (⟨2*d,by omega⟩,⟨d,by omega⟩)

theorem guard_legal (hk : 2 ≤ k) (B C : Letter d) (b : 0 < cell B 0) :
    Legal k (guard d) B C := by
  refine ⟨b,?_⟩
  intro i hi _
  have e := rest_add (f:=cell (guard d)) (show k-1-i < k by omega)
  have eq : ∑ j ∈ range k, cell (guard d) j = 2*d := by
    rw [← mass, mass_eq]
    exact min_eq_left (Nat.mul_le_mul_right _ hk)
  rw [eq] at e
  have lo : cell (guard d) (k-1-i) ≤ d := min_le_left _ _
  unfold others
  omega

def Pass (k d p t : ℕ) :=
  ∃ f : State d t → Fin (5*d+2),
    ∀ x y, step k x y → (f x).val+p ≤ sizeOfRow k x.1 + (f y).val

theorem pass_iff (hr : 0 < r) (hd : d ≤ 3*r*t) :
    Pass (2*r) d p t ↔ Palette.Pass (2*r) d p := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun A B => f (state (2*r) t A B),?_⟩
    intro A B C h
    rw [mass_eq]
    exact hf (state (2*r) t A B) (state (2*r) t B C)
      ⟨rfl,(state_step hr hd A B C).mpr h⟩
  rintro ⟨f,hf⟩
  let pre (x : State d t) := univ.filter fun A : Letter d => state (2*r) t A x.1 = x
  let g (x : State d t) : ℕ := (pre x).sup fun A => (f A x.1).val
  have upper (x : State d t) : g x ≤ 5*d+1 :=
    Finset.sup_le (fun A _ => Nat.le_of_lt_succ (f A x.1).isLt)
  refine ⟨fun x => ⟨g x,Nat.lt_succ_of_le (upper x)⟩,?_⟩
  rintro x y ⟨ey,go⟩
  change g x+p ≤ sizeOfRow (2*r) x.1 + g y
  have after : (f x.1 y.1).val ≤ g y :=
    le_sup (f:=fun A => (f A y.1).val) (mem_filter.mpr ⟨mem_univ _,ey.symm⟩)
  rw [← mass_eq]
  have base := hf (guard d) x.1 y.1 (guard_legal (by omega) _ _ go.1)
  suffices g x ≤ mass (2*r) x.1 + g y - p by omega
  apply Finset.sup_le
  intro A mem
  have eq := (mem_filter.mp mem).2
  have e := hf A x.1 y.1 ((state_step hr hd A x.1 y.1).mp (by rw [eq]; exact go))
  omega

def evaluate (r t : ℕ) : Bool :=
  let d := t*(3*r-1)
  Relax.evaluate (A:=State d t) (step (2*r)) (fun x => sizeOfRow (2*r) x.1) (r*t) (5*d+1)

theorem evaluate_iff (hr : 2 ≤ r) (ht : 0 < t) :
    evaluate r t = true ↔ Claim r (t*(3*r-1)) := by
  have h : t*(3*r-1) ≤ 3*r*t := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold evaluate
  rw [Relax.evaluate_iff]
  exact (pass_iff (by omega) h).trans (Palette.exact_iff hr ht).symm

theorem same (hr : 2 ≤ r) (ht : 0 < t) :
    evaluate r t = Palette.evaluate r t := by
  apply Bool.eq_iff_iff.mpr
  rw [evaluate_iff hr ht,Palette.evaluate_iff hr ht]

theorem vertices (d t : ℕ) :
    Fintype.card (State d t) = (2*d+1)*(d+1)^2*(6*t+1) := by
  simp [State,Letter]
  ring

theorem strict (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    Fintype.card (State d t) < Fintype.card (Node d) := by
  rw [vertices,Palette.vertices]
  have h : 5*t ≤ d := by rw [hd,mul_comm t]; exact Nat.mul_le_mul_right _ (by omega)
  have q := Nat.mul_lt_mul_of_pos_left (show 6*t+1 < 2*d+1 by omega)
    (show 0 < (2*d+1)*(d+1)^2 by positivity)
  nlinarith only [q]

end E612.Odd.Loads
