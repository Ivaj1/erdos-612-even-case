import Odd.Wave
import Odd.Tally

namespace E612.Odd.Discharge.Wave
open Scalar Palette Finset
variable {k m t R d i : ℕ}

theorem feasible {x y z p q w c : ℕ} (le : c ≤ k)
    (a : x ≤ (k-c)*p) (b : y ≤ c*q) (e : z ≤ (k-c)*w) :
    Pivot k x y z p q w :=
  ⟨c,le,b,Nat.add_le_add b a,Nat.add_le_add b e,by rw [Nat.mul_add];omega⟩

namespace Params
variable (h : Params m t R d)
include h

theorem paid (j : ℕ) :
    x m t j ≤ 2*R*v m t j ∧ y m t j ≤ 2*R*v m t j := by
  have u := Nat.le_mul_of_pos_right (2*R) (h.pos j)
  have := h.xy j
  omega

theorem pivot (i : ℕ) :
    Pivot (2*(4*R)) (widths m t d i) (widths m t d (i+1)) (widths m t d (i+2))
      (caps m t i) (caps m t (i+1)) (caps m t (i+2)) := by
  have z := h.tall.2.1
  have e : 2*(4*R)-2*R=6*R := by omega
  have f : 2*(4*R)-6*R=2*R := by omega
  obtain ⟨j,rfl|rfl|rfl⟩ := cases3 i
  · simp only [widths,caps,a0,a1,a2]
    exact feasible (c:=2*R) (by omega) (by rwa [e]) (h.paid j).1
      (by rw [e];exact (h.paid j).2.trans (Nat.mul_le_mul_right _ (by omega)))
  · change Pivot _ _ (widths _ _ _ (3*j+2)) (widths _ _ _ (3*j+3))
      _ (caps _ _ (3*j+2)) (caps _ _ (3*j+3))
    simp only [widths,caps,a1,a2,a3]
    exact feasible (c:=2*R) (by omega)
      (by rw [e];exact (h.paid j).1.trans (Nat.mul_le_mul_right _ (by omega)))
      (h.paid j).2 (by rwa [e])
  · change Pivot _ _ (widths _ _ _ (3*j+3)) (widths _ _ _ (3*j+4))
      _ (caps _ _ (3*j+3)) (caps _ _ (3*j+4))
    simp only [widths,caps,a2,a3,a4]
    exact feasible (c:=6*R) (by omega) (by rw [f];exact (h.paid j).2) z
      (by rw [f];exact (h.paid (j+1)).1)

theorem word : Word (2*(4*R)) d (3*(2*m)) (widths m t d) (caps m t) := by
  have := h.len
  have := h.band.bot
  have := h.tall
  refine ⟨by omega, wa _ _ _,wu _ _,?_,?_,?_,h.pivot⟩
  · intro i
    obtain ⟨j,aj⟩ := cases3 i
    have := h.xy j
    rcases aj with rfl|rfl|rfl <;> simp only [widths,a0,a1,a2] <;> omega
  · intro i
    obtain ⟨j,aj⟩ := cases3 i
    have := h.pos j
    rcases aj with rfl|rfl|rfl <;> simp only [caps,a0,a1,a2] <;> omega
  · intro i
    obtain ⟨j,rfl|rfl|rfl⟩ := cases3 i
    · simpa only [widths,caps,a0,a1,a2] using h.inside j
    · rw [show 3*j+1+1=3*j+2 by omega,show 3*j+1+2=3*j+3 by omega]
      simp only [widths,caps,a1,a2,a3]
      have := h.inside j
      omega
    · rw [show 3*j+2+1=3*j+3 by omega,show 3*j+2+2=3*j+4 by omega]
      simp only [widths,caps,a2,a3,a4]
      exact h.outside j

theorem total :
    ∑ i ∈ range (3*(2*m)), widths m t d i = (4*R)*t*(3*(2*m))+2*m*t := by
  have e := h.word.orbit 2
  simp only [show ∀ j, 2+3*j+1=3*j+3 by intro j;omega,caps,a3,
    sum_const,card_range,smul_eq_mul] at e
  have z := congrArg (· * m) h.band.total
  unfold widths at *
  linarith only [e,z]

theorem alarm_on (j : ℕ) :
    alarm d (cutoff t) (widths m t d) (caps m t) (3*j)=1 := by
  have := h.xy j
  have := h.tall
  have := h.band.bot
  unfold alarm
  apply ite_eq_left
  unfold small cutoff
  rw [show 3*j+1+1=3*j+2 by omega]
  simp only [widths,caps,a0,a1,a2,a3]
  omega

theorem saturated :
    tally d (cutoff t) (3*(2*m)) (widths m t d) (caps m t) = 2*m := by
  let F := alarm d (cutoff t) (widths m t d) (caps m t)
  have e : 3 * (∑ i ∈ range (3*(2*m)), F i) ≤ 3*(2*m) := h.word.sparse _
  have z := Scalar.three F (2*m) 0
  simp only [zero_add] at z
  have low : 2*m ≤ ∑ j ∈ range (2*m), (F (3*j)+F (3*j+1)+F (3*j+2)) := by
    have bound (j : ℕ) : 1 ≤ F (3*j)+F (3*j+1)+F (3*j+2) := by
      have : F (3*j)=1 := h.alarm_on j
      omega
    simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
      (sum_le_sum (s:=range (2*m)) (fun j _ => bound j))
  change (∑ i ∈ range (3*(2*m)), F i) = 2*m
  omega

end Params
end E612.Odd.Discharge.Wave
