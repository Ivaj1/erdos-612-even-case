import Odd.CrossLocal
/-! For t=9 carry the price through some nonlight edges. A cut is
allowed only when each side remains smaller than the missing width,
and we stay short of the next critical sum, 14r. -/
namespace E612.Odd.Cross.Nine
set_option maxHeartbeats 3200000
variable {r d L x y z R p q w : ℕ}

def lit (r d x z : ℕ) := x+z+77<14*r ∧ 2*x+z<d ∧ x+2*z<d
instance (r d x z : ℕ) : Decidable (lit r d x z) := by unfold lit;infer_instance

theorem flip : lit r d x z ↔ lit r d z x := by unfold lit;omega

def reach (r d x z : ℕ) : ℚ :=
  min (14*(r:ℚ)-77-x-z)
    (min (((d:ℚ)-2*x-z)/2) (((d:ℚ)-x-2*z)/2))

theorem below {k : ℚ} (e : k < reach r d x z) :
    k < 14*(r:ℚ)-77-x-z ∧ k < ((d:ℚ)-2*x-z)/2 ∧ k < ((d:ℚ)-x-2*z)/2 := by
  simpa only [reach,lt_min_iff] using e

theorem active (e : 0 < reach r d x z) : lit r d x z := by
  obtain ⟨a,b,c⟩ := below e
  unfold lit
  exact_mod_cast (show (x:ℚ)+z+77<14*r ∧ 2*(x:ℚ)+z<d ∧ (x:ℚ)+2*z<d by
    exact ⟨by linarith,by linarith,by linarith⟩)

structure End (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  rank : 3000 ≤ r
  deg : d=9*(3*r-1)
  start : lit r d z R
  stop : ¬ lit r d L x

namespace End
variable (h : End r d L x y z R p q w)
include h

theorem data :
    13*r+w+68 < y ∧ 2*y ≤ d+2*p ∧ d ≤ 2*(x+y) ∧ (w ≤ p+q ∨ w+q ≤ 2*p) := by
  have hr := h.rank
  have hd := h.deg
  have a := h.start
  have b := h.stop
  have c := h.left
  have e := h.eq
  have f := h.right
  unfold lit at a b
  omega

theorem room : reach r d R z ≤ (p:ℚ)+q := by
  have b := h.stop
  have c := h.left
  have e := h.eq
  have f := h.right
  unfold lit at b
  by_contra! no
  obtain ⟨a,j,k⟩ := below no
  have o : R+z+77+(p+q)<14*r := by
    exact_mod_cast (show (R:ℚ)+z+77+(p+q)<14*r by linarith)
  have t : 2*R+z+2*(p+q)<d := by
    exact_mod_cast (show 2*(R:ℚ)+z+2*(p+q)<d by linarith)
  have u : R+2*z+2*(p+q)<d := by
    exact_mod_cast (show (R:ℚ)+2*z+2*(p+q)<d by linarith)
  omega

theorem bound :
    p*(g r x p)^2/2 + q*(g r y q)^2 + 2*depth d y w*g r y q +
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

theorem coarse :
    ((p:ℚ)+q)*r^2/2-r*((d:ℚ)+q) - (r:ℚ)^2 - 2*r*p ≤ boundary r d x y z p q w := by
  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by
    exact_mod_cast h.data.2.2.1
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have v : (0:ℚ)<q := by exact_mod_cast h.mid
  have f : (y:ℚ) ≤ 2*r*q := by
    have w := h.last
    have aux := h.two
    have b : y ≤ 2*r*q := Nat.le_of_mul_le_mul_right (by omega) w
    exact_mod_cast b
  have gy : -(r:ℚ) ≤ g r y q := by unfold g;field_simp;linarith
  have f₁ : -((r:ℚ)^2)-2*r*p ≤ 2*depth d y w*g r y q := by
    obtain ⟨a,b,_,_⟩ := h.data
    have d₁ : 13*(r:ℚ)+w+68 < y := by exact_mod_cast a
    have d₂ : 2*(y:ℚ) ≤ d+2*p := by exact_mod_cast b
    have d₃ : (d:ℚ) ≤ 27*r := by
      exact_mod_cast (show d≤27*r by have := h.deg;omega)
    have hi : g r y q ≤ (r:ℚ) := by unfold g;simp;positivity
    have c := Nat.cast_nonneg (α:=ℚ) w
    have t : 0 ≤ (r:ℚ) := by positivity
    have v₁ : 0 ≤ depth d y w + r/2 := by unfold depth;linarith
    have v₂ : depth d y w ≤ (p:ℚ) := by unfold depth;linarith
    rcases le_total 0 (depth d y w) with f|f
    · linarith only [mul_nonneg f (sub_nonneg.mpr gy),sq_nonneg (r:ℚ),
        mul_le_mul_of_nonneg_left v₂ t]
    linarith only [mul_nonneg_of_nonpos_of_nonpos f (sub_nonpos.mpr hi),
      mul_nonneg t v₁,mul_nonneg t (Nat.cast_nonneg (α:=ℚ) p)]
  have g₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p-r))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q-r))
  have eq : (x:ℚ)+y+z=d+q := by exact_mod_cast h.eq
  have h₁ := congrArg (fun v => (r:ℚ)*v) (gap_eq r x h.prev)
  have h₂ := congrArg (fun v => (r:ℚ)*v) (gap_eq r y h.mid)
  have h₃ := congrArg (fun v => (r:ℚ)*v) eq
  have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) z) (Nat.cast_nonneg (α:=ℚ) r)
  have rest : 2*depth d y w*g r y q ≤ half r d y q z + full r z w := by
    have ey := mul_nonneg (sub_nonneg.mpr (show g r y q ≤ (r:ℚ)+1 by
      unfold g;have hn : 0 ≤ (y:ℚ)/q := by positivity
      linarith)) (mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two))
    have s := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
    have e := gap_eq r z h.last
    unfold half full depth
    linarith only [g₁,s,ey,e,congrArg (fun v => g r y q*v) e,congrArg (fun v => (r:ℚ)*v) e]
  unfold boundary bond
  have bd : ((p:ℚ)+q)*r^2/2-r*((d:ℚ)+q) ≤ bond r d x p y q/2 := by
    unfold bond half
    linarith only [a,b,h₁,h₂,h₃,h₄,ex]
  unfold bond at bd
  linarith only [bd,rest,f₁]

theorem large (big : 60 ≤ p+q) :
    allowance r (reach r d R z) ≤ boundary r d x y z p q w := by
  apply le_trans _ h.coarse
  have hr : 3000 ≤ (r:ℚ) := by exact_mod_cast h.rank
  have hd : (d:ℚ) ≤ 27*r := by
    exact_mod_cast (show d≤27*r by have := h.deg;omega)
  have hp : (60:ℚ) ≤ p+q := by exact_mod_cast big
  have m : max 0 (reach r d R z - 60) ≤ (p:ℚ)+q-60 :=
    max_le (by linarith) (by linarith [h.room])
  unfold allowance
  apply le_trans (mul_le_mul_of_nonneg_left m (by positivity))
  have rr := mul_le_mul_of_nonneg_left hr (show 0 ≤ (p:ℚ)+q-60 by linarith)
  have z : ((r:ℚ)+1)/4*((p:ℚ)+q-60) ≤ ((p:ℚ)+q)*r/2-(d+q)-r-2*p := by
    linarith only [rr,hr,hd,hp,Nat.cast_nonneg (α:=ℚ) q]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℚ) r)]

theorem pay : allowance r (reach r d R z) ≤ boundary r d x y z p q w := by
  by_cases big : 60 ≤ p+q
  · exact h.large big
  have sm : (p:ℚ)+q < 60 := by exact_mod_cast (not_le.mp big)
  unfold allowance
  rw [max_eq_left (by linarith [h.room]),mul_zero]
  have e := h.bound
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two)
  have gy := gap_eq r y h.mid
  have hq : (0:ℚ)<q := by exact_mod_cast h.mid
  have hr := h.rank
  have hd := h.deg
  obtain ⟨low,hi,_,hw⟩ := h.data
  have m : 0 ≤ q*(g r y q)^2 + 2*depth d y w*g r y q := by
    by_cases small : q ≤ 13
    · have l := Nat.mul_le_mul_left r small
      have yy : (r:ℚ)*q ≤ y := by exact_mod_cast (show r*q ≤ y by omega)
      have dd : (y:ℚ)+r*q ≤ d+2*w := by exact_mod_cast (show y+r*q ≤ d+2*w by omega)
      have neg : g r y q ≤ 0 := by apply nonpos_of_mul_nonpos_right _ hq;linarith
      have sign : q*g r y q + 2*depth d y w ≤ 0 := by unfold depth;linarith
      linarith only [mul_nonneg_of_nonpos_of_nonpos sign neg]
    have l := Nat.mul_le_mul_left r (show 14≤q by omega)
    have yy : (y:ℚ) ≤ r*q := by exact_mod_cast (show y ≤ r*q by omega)
    have dd : (d:ℚ)+2*w ≤ y+r*q := by exact_mod_cast (show d+2*w ≤ y+r*q by omega)
    have pos : 0 ≤ g r y q := by apply nonneg_of_mul_nonneg_right _ hq;linarith
    have sign : 0 ≤ q*g r y q + 2*depth d y w := by unfold depth;linarith
    linarith only [mul_nonneg sign pos]
  linarith only [e,m,a,b]
end End
end E612.Odd.Cross.Nine
