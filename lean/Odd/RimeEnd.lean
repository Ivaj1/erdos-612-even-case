import Odd.StripCycle

/-! A smaller-rank endpoint estimate. For m = max(p,q) we keep either
the x or the y square, with tangent 3r/5 once m reaches 32. In the large
case we pay the larger of two possible losses, according to the sign of
the depth. This avoids requiring p+q to be small compared with r. -/
namespace E612.Odd.Cross.Strip.Rime
set_option maxHeartbeats 4500000
variable {r d L x y z R p q w : ℕ}
structure End (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  rank : 81 ≤ r
  deg : d=9*(3*r-1)
  start : lit r d z R
  stop : ¬ lit r d L x

namespace End
variable (h : End r d L x y z R p q w)
include h

theorem data :
    13*r+w < y ∧ 2*y ≤ d+2*p ∧ d ≤ 2*(x+y) ∧ (w ≤ p+q ∨ w+q ≤ 2*p) := by
  have hr := h.rank
  have hd := h.deg
  have a := h.start
  have b := h.stop
  have c := h.left
  have e := h.eq
  have f := h.right
  unfold lit at a b
  omega

theorem room : reach r d R z ≤ max (p:ℚ) q := by
  have b := h.stop
  have c := h.left
  have e := h.eq
  have f := h.right
  unfold lit at b
  by_contra! no
  have xp := lt_of_le_of_lt (le_max_left (p:ℚ) q) no
  have xq := lt_of_le_of_lt (le_max_right (p:ℚ) q) no
  obtain ⟨a,j,k⟩ := below xp
  obtain ⟨_,j',k'⟩ := below xq
  have o : R+z+9+p<14*r := by
    exact_mod_cast (show (R:ℚ)+z+9+p<14*r by linarith)
  have t : 2*R+z+p+q<d := by
    exact_mod_cast (show 2*(R:ℚ)+z+p+q<d by linarith)
  have u : R+2*z+2*p<d := by
    exact_mod_cast (show (R:ℚ)+2*z+2*p<d by linarith)
  omega

theorem bound :
    p*(g r x p)^2/2 + (3*q/2+2*w:ℚ)*(g r y q)^2 + 2*depth d y w*g r y q +
      2*w*(g r y q+g r z w) ≤ boundary r d x y z p q w := by
  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by
    exact_mod_cast h.data.2.2.1
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have ey := mul_nonneg (sub_nonneg.mpr (show g r y q ≤ (r:ℚ) by unfold g; simp;positivity))
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two))
  have g₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
  have g₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
  have e := gap_eq r z h.last
  unfold boundary half bond full depth
  unfold half
  linarith only [ex,ey,g₁,g₂,congrArg (fun v => g r y q*v) e,e,congrArg (fun v => (r:ℚ)*v) e]


omit h in
theorem smallSquare {m u : ℕ} (hr : 81 ≤ r) (pm : 0 < m) (small : u+10 ≤ 14*r+m) :
    reserve r m ≤ (m:ℚ)*(g r u m)^2/2 := by
  have rn : (81:ℚ) ≤ r := by exact_mod_cast hr
  have un : (u:ℚ)+10 ≤ 14*r+m := by exact_mod_cast small
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (sq_nonneg (g r u m-r/3))
  have b := congrArg (fun v => (r:ℚ)*v) (gap_eq r u pm)
  unfold reserve
  rcases le_total (m:ℚ) 17 with l|l
  · rw [max_eq_left (by linarith),mul_zero];positivity
  rw [max_eq_right (by linarith)]
  have t : (0:ℚ) ≤ r := by positivity
  have z : ((r:ℚ)+1)/4*(m-17:ℚ) ≤ 5*r*m/18-(14*r+m-10)/3 := by
    linarith only [mul_le_mul_of_nonneg_right rn (sub_nonneg.mpr l),rn,l]
  linarith only [a,b,mul_le_mul_of_nonneg_left z t,mul_le_mul_of_nonneg_left un t]

omit h in
theorem largeSquare {m u : ℕ} (hr : 81 ≤ r) (big : 32 ≤ m) (small : u+10 ≤ 14*r+m) :
    reserve r m + max ((r:ℚ)^2) (2*r*m) ≤ (m:ℚ)*(g r u m)^2/2 := by
  have rn : (81:ℚ) ≤ r := by exact_mod_cast hr
  have l : (32:ℚ) ≤ m := by exact_mod_cast big
  have un : (u:ℚ)+10 ≤ 14*r+m := by exact_mod_cast small
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (sq_nonneg (g r u m-3*r/5))
  have b := congrArg (fun v => (r:ℚ)*v) (gap_eq r u (by omega : 0 < m))
  have t : (0:ℚ) ≤ r := by positivity
  unfold reserve
  rw [max_eq_right (by linarith)]
  have z : ((r:ℚ)+1)/4*(m-17:ℚ) + max (r:ℚ) (2*m) ≤
      21*r*m/50-3/5*(14*r+m-10) := by
    rcases max_choice (r:ℚ) (2*m) with e|e <;> rw [e] <;>
      linarith only [mul_le_mul_of_nonneg_right rn (sub_nonneg.mpr l),rn,l]
  have m1 : max ((r:ℚ)^2) (2*r*m) ≤ r*max (r:ℚ) (2*m) := by
    apply max_le
    · simpa only [pow_two] using mul_le_mul_of_nonneg_left (le_max_left (r:ℚ) (2*m)) t
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (r:ℚ) (2*m)) t]
  linarith only [a,b,m1,mul_le_mul_of_nonneg_left z t,mul_le_mul_of_nonneg_left un t]

theorem loss : -max ((r:ℚ)^2) (2*r*max (p:ℚ) q) ≤ 2*depth d y w*g r y q := by
  obtain ⟨a,b,_,_⟩ := h.data
  have d₁ : 13*(r:ℚ)+w < y := by exact_mod_cast a
  have d₂ : 2*(y:ℚ) ≤ d+2*p := by exact_mod_cast b
  have d₃ : (d:ℚ) ≤ 27*r := by exact_mod_cast (show d≤27*r by have := h.deg;omega)
  have hi : g r y q ≤ (r:ℚ) := by unfold g;simp;positivity
  have v : (0:ℚ)<q := by exact_mod_cast h.mid
  have f : (y:ℚ) ≤ 2*r*q := by
    have w := h.last
    have aux := h.two
    have b : y ≤ 2*r*q := Nat.le_of_mul_le_mul_right (by omega) w
    exact_mod_cast b
  have gy : -(r:ℚ) ≤ g r y q := by unfold g;field_simp;linarith
  have t : 0 ≤ (r:ℚ) := by positivity
  have v₁ : 0 ≤ depth d y w + r/2 := by unfold depth;linarith
  have v₂ : depth d y w ≤ max (p:ℚ) q := by
    unfold depth;linarith [le_max_left (p:ℚ) q,Nat.cast_nonneg (α:=ℚ) w]
  rcases le_total 0 (depth d y w) with f|f
  · linarith only [mul_nonneg f (sub_nonneg.mpr gy),mul_le_mul_of_nonneg_left v₂ t,
      le_max_right ((r:ℚ)^2) (2*r*max (p:ℚ) q)]
  linarith only [mul_nonneg_of_nonpos_of_nonpos f (sub_nonpos.mpr hi),mul_nonneg t v₁,
    le_max_left ((r:ℚ)^2) (2*r*max (p:ℚ) q)]

theorem pay : reserve r (reach r d R z) ≤ boundary r d x y z p q w := by
  have e := h.bound
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two)
  have f := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
  have gy := gap_eq r y h.mid
  have hq : (0:ℚ)<q := by exact_mod_cast h.mid
  have hr := h.rank
  have hd := h.deg
  obtain ⟨low,hi,_,_⟩ := h.data

  have wd := h.last
  have x1 : x+10 ≤ 14*r+q := by have := h.eq;omega
  have y1 : y+10 ≤ 14*r+p := by omega
  have le : reserve r (reach r d R z) ≤ reserve r (max (p:ℚ) q) := by
    unfold reserve
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h.room 17)) (by positivity)
  apply le_trans le
  by_cases big : 32 ≤ max p q
  · have rest := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
    have err := h.loss
    rcases le_total p q with l|l
    · rw [max_eq_right (by exact_mod_cast l : (p:ℚ)≤q)] at err ⊢
      linarith only [e,rest,err,b,a,f,largeSquare hr (m:=q) (u:=y) (by omega) (by omega)]
    rw [max_eq_left (by exact_mod_cast l : (q:ℚ)≤p)] at err ⊢
    linarith only [e,rest,err,b,f,largeSquare hr (m:=p) (u:=x) (by omega) (by omega)]
  have m : 0 ≤ ((q:ℚ)+2*w)*(g r y q)^2 + 2*depth d y w*g r y q := by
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
      linarith only [mul_nonneg_of_nonpos_of_nonpos sign neg,
        mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))]
    have l := Nat.mul_le_mul_left r (show 14≤q by omega)
    have l2 := Nat.mul_le_mul_left (r-1) (show 14≤q by omega)
    rw [Nat.sub_mul r 1 q,one_mul] at l2
    have yy : (y:ℚ)+q ≤ r*q := by exact_mod_cast (show y+q ≤ r*q by omega)
    have dd : (d:ℚ) ≤ (y:ℚ)+r*q := by exact_mod_cast (show d ≤ y+r*q by omega)
    have pos : 1 ≤ g r y q := by apply le_of_mul_le_mul_left _ hq;linarith
    have sign : 0 ≤ ((q:ℚ)+2*w)*g r y q + 2*depth d y w := by
      unfold depth
      linarith [mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg (α:=ℚ) w)]
    linarith only [mul_nonneg sign (show 0 ≤ g r y q by linarith)]

  rcases le_total p q with l|l
  · rw [max_eq_right (by exact_mod_cast l : (p:ℚ)≤q)]
    linarith only [e,m,b,a,smallSquare hr h.mid (u:=y) (by omega)]
  rw [max_eq_left (by exact_mod_cast l : (q:ℚ)≤p)]
  linarith only [e,m,b,f,smallSquare hr h.prev (u:=x) (by omega)]
end End
end E612.Odd.Cross.Strip.Rime
