import Odd.StripCycle

/-! A one-sided payment at an endpoint of a run of selected cuts.
Retain the contribution of the small final layer instead of bounding
the whole endpoint solely by the distance to the nearest wall. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {r d L x y z R p q w : ℕ}

namespace End
variable (h : End r d L x y z R p q w)
include h

theorem margin (small : p+q<100) :
    p*(g r x p)^2/2 + q*(g r y q)^2/2 +
      (if 3*z ≤ r then (r:ℚ)^2/2 else 0) ≤ boundary r d x y z p q w := by
  have rn : 193 ≤ (r:ℚ) := by exact_mod_cast h.rank
  have big : ¬100 ≤ p+q := by omega
  have gy := gap_eq r y h.mid
  have hq : (0:ℚ)<q := by exact_mod_cast h.mid
  have hr := h.rank
  have hd := h.deg
  obtain ⟨low,hi,_,_⟩ := h.data
  have ey := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two)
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
  obtain ⟨m,easy⟩ := both
  split_ifs with short
  swap
  · linarith only [m,h.bound,ey]
  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by exact_mod_cast h.data.2.2.1
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have gz := gap_eq r z h.last
  have u : -(r:ℚ) ≤ g r y q := by
    have e : y ≤ 2*r*q := Nat.le_of_mul_le_mul_right (by have := h.two; omega) h.last
    have e' : (y:ℚ) ≤ 2*r*q := by exact_mod_cast e
    apply le_of_mul_le_mul_left _ hq
    linarith
  have tz : 3*(z:ℚ)≤r := by exact_mod_cast short
  have zw := mul_le_mul_of_nonneg_left tz (Nat.cast_nonneg (α:=ℚ) r)
  have zw' := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℚ) z)
  have wt : (1:ℚ) ≤ w := by exact_mod_cast h.last
  have wm := mul_le_mul_of_nonneg_right wt
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) r) (show (0:ℚ) ≤ r-1 by linarith))
  have rr := mul_le_mul_of_nonneg_left rn (Nat.cast_nonneg (α:=ℚ) r)
  unfold boundary bond half full
  unfold depth at easy
  linarith only [easy,ex,ey,gz,zw,zw',wm,rr,rn]


theorem corner (short : 3*z ≤ r) : (r:ℚ)^2/2 ≤ boundary r d x y z p q w := by
  have rn : 193 ≤ (r:ℚ) := by exact_mod_cast h.rank
  by_cases big : 100 ≤ p+q
  · apply le_trans _ h.coarse
    have sum : (100:ℚ) ≤ p+q := by exact_mod_cast big
    have dd : (d:ℚ) ≤ 27*r := by
      exact_mod_cast (show d ≤ 27*r by have := h.deg;omega)
    have a : (r:ℚ)/2 ≤ ((p:ℚ)+q)*r/2-(d+q)-r-2*p := by
      linarith only [rn,dd,sum,Nat.cast_nonneg (α:=ℚ) q,
        mul_le_mul_of_nonneg_right rn (sub_nonneg.mpr sum)]
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℚ) r)]
  have v := h.margin (by omega)
  rw [ite_eq_left short] at v
  linarith only [v,mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p)),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))]
end End
end E612.Odd.Cross.Strip
