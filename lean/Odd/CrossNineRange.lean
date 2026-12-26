import Odd.CrossNineLocal
/-! Gates near the outer boundary of the normalized triangle. All
inequalities concern one window of a word at a single integer rank. -/
namespace E612.Odd.Cross.Nine
set_option maxHeartbeats 3200000
variable {r d x y z p q w L R : ℕ}

structure Path (r d L x y z R p q w : ℕ) : Prop extends Run r d L x y z R p q w where
  rank : 3000 ≤ r
  deg : d=9*(3*r-1)

namespace Path
variable (h : Path r d L x y z R p q w)
include h

theorem basics :
    d+9=27*r ∧ 13*r+68<y ∧ y≤2*r*q ∧ 6≤q ∧
    (x+z)*q+y*(p+w) ≤ 2*r*q*(p+w) := by
  have hr := h.rank
  have hd := h.deg
  have e := h.left
  have l := h.incoming
  unfold lit at l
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

theorem omit_equal (e : p+w=q) : 13<q := by
  obtain ⟨hd,_,_,_,s⟩ := h.basics
  rw [e,← Nat.add_mul] at s
  have ub := Nat.le_of_mul_le_mul_right s h.mid
  by_contra! no
  have hr := h.rank
  have eq := h.eq
  have := Nat.mul_le_mul_left (2*r) (show q ≤ 13 by omega)
  omega

theorem narrow (low : p+q+w ≤ 27) : 14≤q ∧ x+z ≤ 13*r ∧ p<q ∧ w<q := by
  obtain ⟨hd,wide,yb,hq,s⟩ := h.basics
  have hr := h.rank
  have eq := h.eq
  have pw := h.prev
  have ww := h.last
  have gap := Nat.mul_le_mul_right (27-q-(p+w)) yb
  have s' : (x+z)*q+y*(27-q) ≤ 2*r*q*(27-q) := by
    have e : 27-q=p+w+(27-q-(p+w)) := by omega
    rw [e,Nat.mul_add y,Nat.mul_add (2*r*q)]
    omega
  have qh : q ≤ 25 := by omega
  have ll := h.incoming
  unfold lit at ll
  have el := h.left
  have both : 14≤q ∧ x+z ≤ 13*r := by
    clear gap s
    interval_cases q <;> norm_num at s' ⊢ <;> omega
  omega

theorem inside (low : p+q+w ≤ 27) : x+L ≤ 13*r ∧ R+z ≤ 13*r := by
  have a := h.narrow low
  have b := h.left
  have c := h.eq
  have e := h.right
  omega

theorem cheap (high : 28 ≤ p+q+w) : 0 ≤ cost r 9 p q w := by
  have hr : (3000:ℚ) ≤ r := by exact_mod_cast h.rank
  have pos : (28:ℚ) ≤ p+q+w := by exact_mod_cast high
  have m := mul_le_mul_of_nonneg_right hr (show (0:ℚ) ≤ p+q+w-27 by linarith)
  unfold cost
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) w]
end Path
end E612.Odd.Cross.Nine
