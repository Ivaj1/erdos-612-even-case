import Seams
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

theorem falls (h : Step r L x y z R p q w) (c : p+q+w≤28) :
    8 ≤ (x-L)-(R-z) ∧
    (p+q+w≤27 → 15 ≤ (x-L)-(R-z)) := by
  have u := h.left; have v := h.right; have := minimum_cap h
  omega

def retract (p q w : Int) :=
  (p=15 ∧ q=12 ∧ w=1) ∨ (p=14 ∧ q=12 ∧ w=2) ∨
  (p=13 ∧ q=12 ∧ w=3) ∨ (p=14 ∧ q=13 ∧ w=1)

theorem back (h : Step r L x y z R p q w) (c : p+q+w≤28)
    (b : q<p) : retract p q w ∧ 7*r+28≤x ∧ 7*r+16≤R := by
  have u := h.left; have v := h.right; have := minimum_cap h
  have hw := h.hw;have hr := h.hr
  have l : retract p q w := by unfold retract;omega
  refine ⟨l,?_⟩
  have t := h.triple; have f := h.first;have g := h.last
  rcases l with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem signs (h : Step r L x y z R p q w) (c : p+q+w≤28) :
    (z<L → retract p q w ∧ 7*r+28≤x ∧ 7*r+16≤R) ∧
    (x<R → retract w q p ∧ 7*r+28≤z ∧ 7*r+16≤L) := by
  have u := h.left; have v := h.right
  exact ⟨fun d => back h c (by omega),fun d => back (flip h) (by omega) (by omega)⟩

-- The two halves of the strip use different orientations.
def zone (r A B : Int) := if 7*r+16≤A then (0:Int) else if 7*r+16≤B then 2 else 1

theorem ordered (h : Step r L x y z R p q w) (c : p+q+w≤28) :
    zone r x L≤zone r R z ∧
    (zone r x L=zone r R z →
      (zone r x L=0 → R<x) ∧
      (zone r x L=1 → R≤x ∧ L≤z) ∧
      (zone r x L=2 → L<z)) := by
  have g := signs h c
  have f := h.start; have e := h.finish
  have u := h.left; have v := h.right; have := minimum_cap h
  have hp := h.hp; have hw := h.hw
  have hr := h.hr;have := h.first; have := h.triple;have := h.last
  have u0 : 7*r+16≤x → w<q := by
    intro t
    by_cases d : q<w
    · have t1 := (back (flip h) (by omega) d).2
      unfold lit at *;omega
    by_cases d1 : q=w
    · have v1 : (p=4 ∧ q=12 ∧ w=12) ∨ (p=2 ∧ q=13 ∧ w=13) := by omega
      rcases v1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold lit at * <;> omega
    omega
  have u1 : 7*r+16≤z → p<q := by
    intro t
    by_cases d : q<p
    · have t1 := (back h c d).2
      unfold lit at *;omega
    by_cases d1 : q=p
    · have v1 : (p=12 ∧ q=12 ∧ w=4) ∨ (p=13 ∧ q=13 ∧ w=2) := by omega
      rcases v1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold lit at * <;> omega
    omega
  unfold lit at *
  unfold zone; (repeat' split) <;> omega
end E612.Sweep
