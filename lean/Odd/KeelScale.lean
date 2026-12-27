import Odd.KeelBoxSound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace E612.Odd.Keel.Boxes
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def potential (p q w X Z D u v t : ℚ) :=
  p*u^2/2 + 3*q*v^2/2 + 2*D*v + (X+D)*(u+v) +
    (2*w*C*(C+t)-2*(C+t-v)*Z)

structure Terminal (p q w X Y Z D u v t : ℚ) : Prop where
  tp : 0 ≤ t
  ts : 42*t ≤ C
  wp : 1 ≤ w
  wh : w ≤ 2*max p q
  zp : 0 ≤ Z
  sum : X+Y+Z ≤ 27*C+q*t
  leg : Z ≤ w*(C+v)
  gap : 0 ≤ u+v
  vu : v ≤ C
  dp : -C ≤ 2*D
  dh : D ≤ p*t
  wd : 0 ≤ X+D
  yd : 2*Y-27*C ≤ 2*D
  xx : X=p*(C-u)
  yy : Y=q*(C-v)

variable {p q w X Y Z D u v t : ℚ}

theorem extra (h : Terminal p q w X Y Z D u v t) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    max (-2*max p q*C*C) (7056*C*C-4*(43*C-42*v)*max 0 (1134*C+q*C-42*(X+Y))) ≤
      3528 * (2*w*C*(C+t)-2*(C+t-v)*Z) := by
  have cp : 0 < C := by norm_num [C]
  have wp : 0 ≤ w := by linarith only [h.wp]
  have m := hp.trans (le_max_left p q)
  have pos : 0 ≤ C+t-v := by linarith only [h.vu,h.tp]
  have lim := mul_nonneg (show 0 ≤ C-42*t by linarith only [h.ts])
    (show 0 ≤ C+42*t by linarith only [cp,h.tp])
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left h.leg pos, mul_nonneg wp (sq_nonneg (2*v-t)),
      mul_nonneg m lim, mul_le_mul_of_nonneg_right h.wh (sq_nonneg t)]
  have first : 42*(C+t-v) ≤ 43*C-42*v := by linarith only [h.ts]
  have second : 42*Z ≤ max 0 (1134*C+q*C-42*(X+Y)) := by
    apply le_max_of_le_right
    linarith only [h.sum,mul_le_mul_of_nonneg_left h.ts hq]
  have aux := mul_le_mul first second (by linarith only [h.zp])
    (by linarith only [pos,first])
  linarith only [aux,mul_le_mul_of_nonneg_right h.wp (sq_nonneg C),
    mul_nonneg (mul_nonneg wp cp.le) h.tp]

theorem compare (h : Terminal p q w X Y Z D u v t) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    price p q u v ≤ 3528*potential p q w X Z D u v t := by
  have cp : 0 < C := by norm_num [C]
  have d : -max (v*42) (-2*p*v)*C ≤ 84*D*v := by
    rcases le_total 0 v with e|e
    · linarith only [mul_le_mul_of_nonneg_right h.dp e,
        mul_le_mul_of_nonneg_right (le_max_left (v*42) (-2*p*v)) cp.le]
    linarith only [mul_le_mul_of_nonpos_right h.dh e, mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonneg_left h.ts hp) e,
      mul_le_mul_of_nonneg_right (le_max_right (v*42) (-2*p*v)) cp.le]
  have a : max 0 (2*X+2*Y-27*C) ≤ 2*(X+D) := max_le (by linarith only [h.wd])
    (by linarith only [h.yd])
  unfold price lower potential
  rw [←h.xx,←h.yy,max_eq_right h.gap]
  rw [mul_add (3528:ℚ)]
  apply add_le_add _ (extra h hp hq)
  have k := mul_le_mul_of_nonneg_right a h.gap
  have A := mul_le_mul_of_nonneg_left d (by decide : (0:ℚ) ≤ 84)
  have B := mul_le_mul_of_nonneg_left k (by decide : (0:ℚ) ≤ 1764)
  convert add_le_add (add_le_add (le_refl (1764*(p*u*u+3*q*v*v))) A) B using 1 <;> ring

theorem payout {s : Bool} {m n : ℕ} {e : ℚ} (f : Point s m n u v)
    (h : Terminal m n w X Y Z D u v t)
    (le : if s then 2*e ≤ max (2*(m:ℚ)) (m+n) - 28 else e≤0) :
    (C+t)*C/3 * max 0 e ≤ potential m n w X Z D u v t := by
  have pay := (tested f).trans (compare h (by positivity) (by positivity))
  have cp : 0 < C := by norm_num [C]
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte] at le
    rw [max_eq_left le,mul_zero]
    change 0 ≤ 3528 * _ at pay
    linarith only [pay]
  simp only [↓reduceIte] at le
  have lim : 2*max 0 e ≤ max (max 0 ((m:ℚ)+n-28)) (2*m-28) := by
    rcases max_choice (0:ℚ) e with j|j
    · rw [j,mul_zero]
      exact le_max_of_le_left (le_max_left _ _)
    rw [j]
    rcases max_choice (2*(m:ℚ)) (m+n) with h|h <;> rw [h] at le
    · exact le_max_of_le_right le
    exact le_max_of_le_left (le_max_of_le_right le)
  unfold target at pay
  simp only [↓reduceIte] at pay
  linarith only [pay, mul_le_mul_of_nonneg_right lim (sq_nonneg C),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.ts cp.le) (le_max_left (0:ℚ) e)]

end E612.Odd.Keel.Boxes
