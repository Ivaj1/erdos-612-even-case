import Odd.AnchorBudget

/-! At unit outgoing excess, the second adjacent pair gives
a quadratic payment for the distance of z from r. The sign of
r - z is unrestricted. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {r d L x y z R p q w : ℕ}

namespace End
variable (h : End r d L x y z R p q w)
include h

theorem unit_end (small : p+q<100) (hw : w=1) :
    (p:ℚ)*(g r x p)^2/2 + (q:ℚ)*(g r y q)^2/2 +
      2*((r:ℚ)-z)^2 - 2*r ≤ boundary r d x y z p q w := by
  have big : ¬100 ≤ p+q := by omega
  have gy := gap_eq r y h.mid
  have hq : (0:ℚ)<q := by exact_mod_cast h.mid
  have hr := h.rank
  have hd := h.deg
  obtain ⟨low,hi,_,_⟩ := h.data
  have both : 0 ≤ ((q:ℚ)+2*w)*(g r y q)^2 + 2*depth d y w*g r y q ∧
      -(2:ℚ)*w*r ≤ q*(g r y q)^2 + 2*depth d y w*g r y q := by
    by_cases small : q ≤ 13
    · have l := Nat.mul_le_mul_left r small
      have yy : (r:ℚ)*q ≤ y := by exact_mod_cast (show r*q ≤ y by omega)
      have dd : (y:ℚ)+r*q ≤ d+2*w := by
        exact_mod_cast (show y+r*q ≤ d+2*w by
          by_cases b : q=13
          · omega
          have := Nat.mul_le_mul_left r (show q ≤ 12 by omega)
          omega)
      have neg : g r y q ≤ 0 := by apply nonpos_of_mul_nonpos_right _ hq;linarith
      have sign : q*g r y q + 2*depth d y w ≤ 0 := by unfold depth;linarith
      constructor <;> linarith only [mul_nonneg_of_nonpos_of_nonpos sign neg,
        mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q)),
        mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (Nat.cast_nonneg (α:=ℚ) r)]
    have l := Nat.mul_le_mul_left r (show 14≤q by omega)
    have yy : (y:ℚ)+q ≤ r*q := by exact_mod_cast (show y+q ≤ r*q by omega)
    have dd : (d:ℚ) ≤ (y:ℚ)+r*q := by exact_mod_cast (show d ≤ y+r*q by omega)
    have pos : 1 ≤ g r y q := by apply le_of_mul_le_mul_left _ hq;linarith
    have topg : g r y q ≤ (r:ℚ) := by unfold g;simp;positivity
    have sign : 0 ≤ q*g r y q + 2*depth d y w + 2*w := by unfold depth;linarith
    have pos' : 0 ≤ g r y q := by linarith
    constructor <;> linarith only [mul_nonneg sign pos',
      mul_le_mul_of_nonneg_left topg (Nat.cast_nonneg (α:=ℚ) w),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pos pos') (Nat.cast_nonneg (α:=ℚ) w)]

  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by exact_mod_cast h.data.2.2.1
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have ey := mul_nonneg (show (0:ℚ)≤z+1 by positivity) (gaps h.mid h.last h.two)
  have easy := both.2
  rw [hw] at ey easy ⊢
  simp only [Nat.cast_one,show g r z 1=(r:ℚ)-z by simp [g]] at ey easy
  unfold boundary bond half full
  unfold depth at easy
  push_cast at easy ⊢
  linarith only [ex,ey,easy]

theorem joint (small : p+q<100) (hw : w=1) (rank : 400≤r) :
    reserve r (((p:ℚ)+q+6)/2) ≤ boundary r d x y z p q w := by
  have m := h.unit_end small hw
  have rn : 400 ≤ (r:ℚ) := by exact_mod_cast rank
  have rr := Nat.cast_nonneg (α:=ℚ) r
  have np := Nat.cast_nonneg (α:=ℚ) p
  have sx := mul_nonneg np (sq_nonneg (g r x p-27*(r:ℚ)/200))
  have sy := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q-27*(r:ℚ)/200))
  have sz := sq_nonneg ((r:ℚ)-z-(27*r/200)/4)
  have gx := congrArg (fun v => (r:ℚ)*v) (gap_eq r x h.prev)
  have gy := congrArg (fun v => (r:ℚ)*v) (gap_eq r y h.mid)
  have eq : (x:ℚ)+y+z+9=27*r+q := by
    exact_mod_cast (show x+y+z+9=27*r+q by have := h.eq; have := h.deg;omega)
  have xy := congrArg (fun v => (r:ℚ)*v) eq
  unfold reserve
  by_cases pos : (28:ℚ)≤p+q
  · rw [max_eq_right (by linarith)]
    have unit := mul_le_mul_of_nonneg_right rn rr
    have extra := mul_le_mul_of_nonneg_right unit (sub_nonneg.mpr pos)
    have surplus := mul_nonneg rr (sub_nonneg.mpr pos)
    linarith only [m,sx,sy,sz,gx,gy,xy,rn,unit,extra,surplus,mul_nonneg rr np]
  rw [max_eq_left (by linarith),mul_zero]
  apply le_trans _ h.pay
  unfold reserve
  positivity

end End
end E612.Odd.Cross.Strip
