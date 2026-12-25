import Odd.Contacts

/-! A layer using more than half of the colours is marked with its cap
and the share of its last slot reserved for the preceding layer.
All other layers have just the empty marker. -/
namespace E612.Odd.Mark
open Scalar
variable {r Q x y z p u w d : ℕ}

abbrev Stamp (Q : ℕ) := Σ i : Fin Q, Fin (i.val+1)
abbrev Tag (Q : ℕ) := Option (Stamp Q)

def cap (s : Stamp Q) := s.1.val+1
def count (y u : ℕ) := (y-1)/u+1
def due (r y u x p : ℕ) := x-(2*r-count y u)*p
def limit (r d : ℕ) := (d-1)/(r-1)

def shape (r y u : ℕ) (Y : Tag Q) :=
  match Y with
  | none => y ≤ r*u
  | some s => r*u < y ∧ u=cap s ∧ count y u ≤ 2*r ∧ y+s.2.val ≤ count y u*u

def left (r y x p : ℕ) (Y : Tag Q) :=
  match Y with
  | none => True
  | some s => due r y (cap s) x p ≤ s.2.val

def right (r y z w : ℕ) (Y : Tag Q) :=
  match Y with
  | none => True
  | some s => y+s.2.val+due r y (cap s) z w ≤ count y (cap s)*cap s

def draw (r y u x : ℕ) (X : Tag Q) :=
  match X with
  | none => 0
  | some s => due r y u x (cap s)

def test (r x y z u : ℕ) (X Y Z : Tag Q) :=
  shape r y u Y ∧ right r x y u X ∧ left r z y u Z ∧
    (Y=none → y+draw r y u x X+draw r y u z Z ≤ count y u*u)

instance (r x y z u : ℕ) (X Y Z : Tag Q) : Decidable (test r x y z u X Y Z) := by
  unfold test
  have : Decidable (shape r y u Y) := by cases Y <;> unfold shape <;> dsimp <;> infer_instance
  have : Decidable (right r x y u X) := by cases X <;> unfold right <;> dsimp <;> infer_instance
  have : Decidable (left r z y u Z) := by cases Z <;> unfold left <;> dsimp <;> infer_instance
  infer_instance

theorem le_half (hu : 0 < u) (h : y ≤ r*u) : count y u ≤ r ∨ r=0 := by
  by_cases hr : r=0
  · exact .inr hr
  left
  have := Nat.mul_pos (show 0 < r by omega) hu
  exact (Nat.div_lt_iff_lt_mul hu).mpr (by omega)

theorem draw_eq {X : Tag Q} (hx : shape r x p X) (hy : count y u ≤ r) :
    draw r y u x X = due r y u x p := by
  cases X with
  | none =>
    change x ≤ r*p at hx
    have := Nat.mul_le_mul_right p (show r ≤ 2*r-count y u by omega)
    simp only [draw,due]
    omega
  | some s =>
    simp only [shape] at hx
    simp only [draw,hx.2.1]

theorem sound {X Y Z : Tag Q} (hr : 0 < r) (hu : 0 < u)
    (c : test r x y z u X Y Z)
    (a : shape r x p X) (b : shape r z w Z)
    (l : left r y x p Y) (v : right r y z w Y) :
    contact (2*r) x y z p u w := by
  rcases c with ⟨h,_,_,go⟩
  change count y u ≤ 2*r ∧ y+due r y u x p+due r y u z w ≤ count y u*u
  cases Y with
  | none =>
    have low := (le_half hu (show y ≤ r*u from h)).resolve_right (by omega)
    specialize go rfl
    rw [draw_eq a low,draw_eq b low] at go
    exact ⟨by omega,go⟩
  | some s =>
    simp only [shape] at h
    rw [h.2.1] at *
    simp only [left] at l
    simp only [right] at v
    exact ⟨h.2.2.1,by omega⟩

theorem allocate (hr : 2 ≤ r) (hb : y ≤ d+u) (hy : 0 < y) (hu : 0 < u)
    (e : contact (2*r) x y z p u w) :
    ∃ Y : Tag (limit r d), shape r y u Y ∧ left r y x p Y ∧ right r y z w Y := by
  by_cases h : y ≤ r*u
  · exact ⟨none,h,trivial,trivial⟩
  have low := Nat.div_mul_le_self (y-1) u
  have eq : count y u*u=(y-1)/u*u+u := Nat.succ_mul _ _
  change count y u ≤ 2*r ∧ y+due r y u x p+due r y u z w ≤ count y u*u at e
  have bound : u ≤ limit r d := by
    apply (Nat.le_div_iff_mul_le (show 0 < r-1 by omega)).mpr
    rw [Nat.mul_sub,mul_one,mul_comm u r]
    omega
  let s : Stamp (limit r d) := ⟨⟨u-1,by omega⟩,⟨due r y u x p,by dsimp;omega⟩⟩
  have q : cap s = u := Nat.sub_add_cancel hu
  refine ⟨some s,?_,?_,?_⟩
  · simp only [shape,q]
    exact ⟨by omega,trivial,e.1,show y+due r y u x p ≤ count y u*u by omega⟩
  · simp only [left,q];exact le_rfl
  · simp only [right,q];exact e.2

theorem adjacent {X Y : Tag Q} (hx : shape r x p X) (hy : shape r y u Y)
    (e : x*u+y*p ≤ 2*r*p*u) : X=none ∨ Y=none := by
  cases X <;> cases Y <;> simp
  simp only [shape] at hx hy
  by_cases a : 0 < u
  · have := Nat.mul_lt_mul_of_pos_right hx.1 a
    linarith only [e,this,Nat.mul_le_mul_right p hy.1.le]
  · have pos : 0 < u := by rw [hy.2.1];unfold cap;omega
    contradiction

end E612.Odd.Mark
