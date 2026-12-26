import Odd.CrossLocal
/-! For t=9 carry the price through some nonlight edges. A cut is
allowed only when each side remains smaller than the missing width,
and we stay short of the next critical sum, 14r. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {r d L x y z R p q w : ℕ}

def reserve (r : ℕ) (l : ℚ) : ℚ := ((r:ℚ)+1)*r/4*max 0 (l-17)

def lit (r d x z : ℕ) := x+z+9<14*r ∧ 2*x+z<d ∧ x+2*z<d
instance (r d x z : ℕ) : Decidable (lit r d x z) := by unfold lit;infer_instance

theorem flip : lit r d x z ↔ lit r d z x := by unfold lit;omega

def reach (r d x z : ℕ) : ℚ :=
  min (14*(r:ℚ)-9-x-z)
    (min (((d:ℚ)-2*x-z)/2) (((d:ℚ)-x-2*z)/2))

theorem below {k : ℚ} (e : k < reach r d x z) :
    k < 14*(r:ℚ)-9-x-z ∧ k < ((d:ℚ)-2*x-z)/2 ∧ k < ((d:ℚ)-x-2*z)/2 := by
  simpa only [reach,lt_min_iff] using e

theorem active (e : 0 < reach r d x z) : lit r d x z := by
  obtain ⟨a,b,c⟩ := below e
  unfold lit
  exact_mod_cast (show (x:ℚ)+z+9<14*r ∧ 2*(x:ℚ)+z<d ∧ (x:ℚ)+2*z<d by
    exact ⟨by linarith,by linarith,by linarith⟩)

structure End (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  rank : 193 ≤ r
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
    have d₁ : 13*(r:ℚ)+w < y := by exact_mod_cast a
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

theorem large (big : 100 ≤ p+q) :
    reserve r (reach r d R z) ≤ boundary r d x y z p q w := by
  apply le_trans _ h.coarse
  have hr : 193 ≤ (r:ℚ) := by exact_mod_cast h.rank
  have hd : (d:ℚ) ≤ 27*r := by
    exact_mod_cast (show d≤27*r by have := h.deg;omega)
  have hp : (100:ℚ) ≤ p+q := by exact_mod_cast big
  have m : max 0 (reach r d R z - 17) ≤ (p:ℚ)+q-17 :=
    max_le (by linarith) (by have := h.room;rcases max_choice (p:ℚ) q with e|e <;> linarith)
  unfold reserve
  apply le_trans (mul_le_mul_of_nonneg_left m (by positivity))
  have rr := mul_le_mul_of_nonneg_left hr (show 0 ≤ (p:ℚ)+q-100 by linarith)
  have z : ((r:ℚ)+1)/4*((p:ℚ)+q-17) ≤ ((p:ℚ)+q)*r/2-(d+q)-r-2*p := by
    linarith only [rr,hr,hd,hp,Nat.cast_nonneg (α:=ℚ) q]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℚ) r)]

omit h in
theorem square {m u : ℕ} (hr : 193 ≤ r) (pm : 0 < m) (small : u ≤ 14*r) :
    reserve r m ≤ (m:ℚ)*(g r u m)^2/2 := by
  have rn : (193:ℚ) ≤ r := by exact_mod_cast hr
  have un : (u:ℚ) ≤ 14*r := by exact_mod_cast small
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (sq_nonneg (g r u m-r/3))
  have b := congrArg (fun v => (r:ℚ)*v) (gap_eq r u pm)
  unfold reserve
  rcases le_total (m:ℚ) 17 with l|l
  · rw [max_eq_left (by linarith),mul_zero];positivity
  rw [max_eq_right (by linarith)]
  have t : (0:ℚ) ≤ r := by positivity
  have z : ((r:ℚ)+1)/4*(m-17:ℚ) ≤ 5*r*m/18-14*r/3 := by
    linarith only [mul_le_mul_of_nonneg_right rn (sub_nonneg.mpr l),rn,l]
  linarith only [a,b,mul_le_mul_of_nonneg_left z t,mul_le_mul_of_nonneg_left un t]

theorem pay : reserve r (reach r d R z) ≤ boundary r d x y z p q w := by
  by_cases big : 100 ≤ p+q
  · exact h.large big
  have e := h.bound
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two)
  have f := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
  have gy := gap_eq r y h.mid
  have hq : (0:ℚ)<q := by exact_mod_cast h.mid
  have hr := h.rank
  have hd := h.deg
  obtain ⟨low,hi,_,_⟩ := h.data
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
    have yy : (y:ℚ)+q ≤ r*q := by exact_mod_cast (show y+q ≤ r*q by omega)
    have dd : (d:ℚ) ≤ (y:ℚ)+r*q := by exact_mod_cast (show d ≤ y+r*q by omega)
    have pos : 1 ≤ g r y q := by apply le_of_mul_le_mul_left _ hq;linarith
    have sign : 0 ≤ ((q:ℚ)+2*w)*g r y q + 2*depth d y w := by
      unfold depth
      linarith [mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg (α:=ℚ) w)]
    linarith only [mul_nonneg sign (show 0 ≤ g r y q by linarith)]
  have xx : x ≤ 14*r := by
    have s := h.start
    unfold lit at s
    have := h.right
    have := h.eq
    omega
  have yy : y ≤ 14*r := by omega
  have le : reserve r (reach r d R z) ≤ reserve r (max (p:ℚ) q) := by
    unfold reserve
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h.room 17)) (by positivity)
  apply le_trans le
  rcases max_choice (p:ℚ) q with eq|eq <;> rw [eq]
  · linarith only [e,m,b,f,square hr h.prev xx]
  linarith only [e,m,b,a,square hr h.mid yy]
end End
end E612.Odd.Cross.Strip
