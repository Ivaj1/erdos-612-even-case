import Odd.CrossLocal
/-! Gates near the outer boundary of the normalized triangle. All
inequalities concern one window of a word at a single integer rank. -/
namespace E612.Odd.Cross
set_option maxHeartbeats 3200000
variable {r d x y z p q w L R : ℕ}

structure Eight (r d L x y z R p q w : ℕ) : Prop extends Run r d L x y z R p q w where
  rank : 193 ≤ r
  deg : d=8*(3*r-1)

namespace Eight
variable (h : Eight r d L x y z R p q w)
include h

theorem basics :
    d+8=24*r ∧ d<2*y ∧ y≤2*r*q ∧ 6≤q ∧
    (x+z)*q+y*(p+w) ≤ 2*r*q*(p+w) := by
  have hr := h.rank
  have hd := h.deg
  have e := h.left
  have l := h.incoming
  have yb : y≤2*r*q := Nat.le_of_mul_le_mul_right (by have := h.two;omega) h.last
  refine ⟨by omega,by omega,yb,?_,?_⟩
  · by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q ≤ 5 by omega)
    omega
  have a := h.one
  rw [mul_right_comm (2*r)] at a
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  have := h.two
  omega

theorem omit_equal (e : p+w=q) : 12<q := by
  obtain ⟨hd,_,_,_,s⟩ := h.basics
  rw [e,← Nat.add_mul] at s
  have ub := Nat.le_of_mul_le_mul_right s h.mid
  by_contra! no
  have hr := h.rank
  have eq := h.eq
  by_cases b : q=12
  · rw [b] at ub;omega
  have := Nat.mul_le_mul_left (2*r) (show q ≤ 11 by omega)
  omega

theorem narrow (low : p+q+w ≤ 24) : 13≤q ∧ x+z ≤ 11*r ∧ p<q ∧ w<q := by
  obtain ⟨hd,wide,yb,hq,s⟩ := h.basics
  have hr := h.rank
  have eq := h.eq
  have pw := h.prev
  have ww := h.last
  have gap := Nat.mul_le_mul_right (24-q-(p+w)) yb
  have s' : (x+z)*q+y*(24-q) ≤ 2*r*q*(24-q) := by
    have e : 24-q=p+w+(24-q-(p+w)) := by omega
    rw [e,Nat.mul_add y,Nat.mul_add (2*r*q)]
    omega
  have qh : q ≤ 22 := by omega
  have both : 13≤q ∧ x+z ≤ 11*r := by
    clear gap s
    interval_cases q <;> norm_num at s' ⊢ <;> omega
  omega

theorem inside (low : p+q+w ≤ 24) : x+L ≤ 11*r ∧ R+z ≤ 11*r := by
  have a := h.narrow low
  have b := h.left
  have c := h.eq
  have e := h.right
  omega

theorem cheap (high : 25 ≤ p+q+w) : 0 ≤ cost r 8 p q w := by
  have hr : (193:ℚ) ≤ r := by exact_mod_cast h.rank
  have pos : (25:ℚ) ≤ p+q+w := by exact_mod_cast high
  have m := mul_le_mul_of_nonneg_right hr (show (0:ℚ) ≤ p+q+w-24 by linarith)
  unfold cost
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) w]
end Eight
end E612.Odd.Cross
