import Odd.AtlasLocal
import Odd.AtlasMini
import Odd.AtlasBudget
namespace E612.Odd.Cross.Short
open Strip.Mesh
set_option maxHeartbeats 3200000
def Small (m : Params) := m=six ∨ m=seven ∨ m=oct
structure Path (m : Params) (r d L x y z R p q w : ℕ) : Prop extends Run r d L x y z R p q w where
  shape : Small m
  rank : m.r ≤ r
  deg : d=m.t*(3*r-1)

namespace Path
variable {m : Params} {r d L x y z R p q w : ℕ} (h : Path m r d L x y z R p q w)
include h
theorem basics :
    d+m.t=3*m.t*r ∧ d<2*y ∧ y≤2*r*q ∧ minQ m≤q ∧
    (x+z)*q+y*(p+w) ≤ 2*r*q*(p+w) := by
  have hr := h.rank
  have hd := h.deg
  have e := h.left
  have l := h.incoming
  have yb : y≤2*r*q := Nat.le_of_mul_le_mul_right (by have := h.two;omega) h.last
  refine ⟨?_,by omega,yb,?_,?_⟩
  · rcases h.shape with rfl|rfl|rfl <;> norm_num [six,seven,oct] at hr hd ⊢ <;> omega
  · by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q ≤ minQ m-1 by omega)
    rcases h.shape with rfl|rfl|rfl <;> norm_num [minQ,six,seven,oct] at this hr hd ⊢ <;> omega
  have a := h.one
  rw [mul_right_comm (2*r)] at a
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  have := h.two
  omega

theorem omit_equal (e : p+w=q) : 3*m.t<2*q := by
  obtain ⟨hd,_,_,_,s⟩ := h.basics
  rw [e,← Nat.add_mul] at s
  have ub := Nat.le_of_mul_le_mul_right s h.mid
  by_contra! no
  have hr := h.rank
  have eq := h.eq
  have high : q≤12 := by rcases h.shape with rfl|rfl|rfl <;> norm_num [six,seven,oct] at no <;> omega
  rcases h.shape with rfl|rfl|rfl <;> norm_num [six,seven,oct] at no hr hd <;>
    interval_cases q <;> norm_num at ub <;> omega

theorem inside (low : p+q+w ≤ 3*m.t) :
    (x:ℚ)+L < cut m*scale r ∧ (R:ℚ)+z < cut m*scale r := by
  obtain ⟨hd,wide,yb,hq,s⟩ := h.basics
  have hr := h.rank
  have eq := h.eq
  have pw := h.prev
  have ww := h.last
  have gap := Nat.mul_le_mul_right (3*m.t-q-(p+w)) yb
  have s' : (x+z)*q+y*(3*m.t-q) ≤ 2*r*q*(3*m.t-q) := by
    have e : 3*m.t-q=p+w+(3*m.t-q-(p+w)) := by omega
    rw [e,Nat.mul_add y,Nat.mul_add (2*r*q)]
    omega
  let k := if m.t=6 then 8 else if m.t=7 then 10 else 11
  have both : 3*m.t<2*q ∧ x+z+4 ≤ k*r := by
    clear gap s
    unfold k
    rcases h.shape with rfl|rfl|rfl <;>
      norm_num [six,seven,oct,minQ] at hd hr hq low s' ⊢ <;>
      (have ub : q≤22 := by omega
       interval_cases q <;> norm_num at s' ⊢ <;> omega)
  have a : (x:ℚ)+L+4≤(k:ℚ)*r := by
    exact_mod_cast (show x+L+4≤k*r by have := h.left;omega)
  have b : (R:ℚ)+z+4≤(k:ℚ)*r := by
    exact_mod_cast (show R+z+4≤k*r by have := h.right;omega)
  have E : cut m=k := by rcases h.shape with rfl|rfl|rfl <;> norm_num [cut,six,seven,oct,k]
  have K : (k:ℚ)≤11 := by unfold k;split_ifs <;> norm_num
  rw [E];unfold scale
  constructor <;> linarith only [a,b,K]

theorem cheap (high : 3*m.t < p+q+w) : 0 ≤ cost r m.t p q w := by
  have hr : (32:ℚ) ≤ r := by
    exact_mod_cast (show 32≤r from le_trans (by rcases h.shape with rfl|rfl|rfl <;> decide) h.rank)
  have pos : 3*(m.t:ℚ)+1 ≤ (p:ℚ)+q+w := by exact_mod_cast high
  have M : (m.t:ℚ)≤8 := by rcases h.shape with rfl|rfl|rfl <;> norm_num [six,seven,oct]
  have u := mul_le_mul_of_nonneg_right hr (show (0:ℚ) ≤ p+q+w-3*m.t by linarith)
  unfold cost
  linarith [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) w]
end Path
end E612.Odd.Cross.Short
