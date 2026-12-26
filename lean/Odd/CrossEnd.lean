import Odd.CrossBond

/-! No boundary equality of widths or caps is assumed. The half-share
of a free edge suffices also when it is needed at its opposite end. -/
namespace E612.Odd.Cross.End
set_option maxHeartbeats 3200000
variable {r d t x y z p q w : ℕ} (h : End r t d x y z p q w)
include h

theorem large (big : 60 ≤ p) :
    allowance r (depth d y w) ≤ boundary r d x y z p q w := by
  apply le_trans _ h.coarse
  obtain ⟨hr,_,l,hd⟩ := h.data
  have hp : (60:ℚ) ≤ p := by exact_mod_cast big
  have hw : (0:ℚ) ≤ w := by positivity
  have m : max 0 (depth d y w - 60) ≤ (p:ℚ)-60 := max_le (by linarith) (by linarith)
  unfold allowance
  apply le_trans (mul_le_mul_of_nonneg_left m (by positivity))
  have rr := mul_le_mul_of_nonneg_left (show 193 ≤ (r:ℚ) from hr)
    (show 0 ≤ (p:ℚ)-60 by linarith)
  have rg := mul_le_mul_of_nonneg_left hr (show 0 ≤ (q:ℚ) by positivity)
  have rp : 0 ≤ (r:ℚ) := by positivity
  have eq : ((r:ℚ)+1)*r/4*((p:ℚ)-60) =
      (r:ℚ)*(((r:ℚ)+1)/4*((p:ℚ)-60)) := by ring
  rw [eq,show ((p:ℚ)+q)*r^2/2-r*((d:ℚ)+q)-2*r*depth d y w =
     (r:ℚ)*(((p:ℚ)+q)*r/2-(d+q)-2*depth d y w) by ring]
  apply mul_le_mul_of_nonneg_left _ rp
  linarith only [rr,rg,hr,hd,l,hw,hp,Nat.cast_nonneg (α:=ℚ) q]

theorem ordinary (alt : y ≤ r*q ∨ 2*y ≤ d+2*w+(y-r*q)) :
    0 ≤ boundary r d x y z p q w := by
  have e := h.bound
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two)
  have gy := gap_eq r y h.mid
  have hq : (0:ℚ)<q := by exact_mod_cast h.mid
  have m : 0 ≤ q*(g r y q)^2 + 2*depth d y w*g r y q := by
    rcases alt with c|c
    · have yc : (y:ℚ) ≤ r*q := by exact_mod_cast c
      have pos : 0 ≤ g r y q := by apply nonneg_of_mul_nonneg_right _ hq;linarith
      have := h.data.2.1
      positivity
    have := h.wide
    have z : (y:ℚ)+r*q ≤ d+2*w := by exact_mod_cast (show y+r*q ≤ d+2*w by omega)
    have sign : q*g r y q + 2*depth d y w ≤ 0 := by unfold depth;linarith
    have ng : g r y q ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hq
      linarith [h.data.2.1]
    linarith only [mul_nonneg_of_nonpos_of_nonpos sign ng]
  linarith only [m,e,a,b]

theorem near (small : p<60) (eight : t=8) (twelve : q=12) :
    0 ≤ boundary r d x y z p q w := by
  subst t q
  by_cases pos : y ≤ r*12
  · exact h.ordinary (.inl pos)
  have hr := h.rank
  have hd := h.deg
  have stop := h.stop
  have sum := h.eq
  have left := gaps h.prev h.mid h.one
  have right := gaps h.mid h.last h.two
  have gx := gap_eq r x h.prev
  have gy := gap_eq r y h.mid
  have gz := gap_eq r z h.last
  have up : (y:ℚ) ≤ r*12+60 := by exact_mod_cast (show y ≤ r*12+60 by omega)
  have low : (r:ℚ)*12 ≤ y := by exact_mod_cast (not_le.mp pos).le
  have rr : 193 ≤ (r:ℚ) := by exact_mod_cast hr
  have h₁ : -5 ≤ g r y 12 := by norm_num at gy;linarith
  have h₂ : g r y 12 ≤ 0 := by norm_num at gy;linarith
  have h₃ : (x:ℚ)+z+y=24*r+4 := by exact_mod_cast (show x+z+y=24*r+4 by omega)
  have eq : (p:ℚ)*(g r x p+g r y 12)+w*(g r y 12+g r z w)=
      ((p:ℚ)+w-12)*(r+g r y 12)-4 := by norm_num at gy;linarith only [gx,gy,gz,h₃]
  have gg : 0 ≤ (p:ℚ)*(g r x p+g r y 12)+w*(g r y 12+g r z w) :=
    add_nonneg (mul_nonneg (by positivity) left) (mul_nonneg (by positivity) right)
  have ge : 13 ≤ p+w := by
    by_contra! no
    have z : (p:ℚ)+w ≤ 12 := by exact_mod_cast (show p+w≤12 by omega)
    linarith only [gg,eq,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z)
      (by linarith : 0 ≤ (r:ℚ)+g r y 12)]
  have gp : (13:ℚ) ≤ p+w := by exact_mod_cast ge
  have m := mul_le_mul_of_nonneg_right
    (show (1:ℚ) ≤ (p:ℚ)+w-12 by linarith) (show 0 ≤ (r:ℚ)+g r y 12 by linarith)
  have sq := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p-2))
  have z := h.data.2.2.1
  have s := mul_le_mul_of_nonpos_right (show depth d y w ≤ (p:ℚ) by linarith) h₂
  have sm : (p:ℚ) < 60 := by exact_mod_cast small
  have hit := h.bound
  norm_num at hit
  linarith only [hit,eq,m,sq,s,sm,rr,h₁,sq_nonneg (g r y 12)]

theorem pay : allowance r (depth d y w) ≤ boundary r d x y z p q w := by
  by_cases big : 60 ≤ p
  · exact h.large big
  have sm : (p:ℚ)<60 := by exact_mod_cast (not_le.mp big)
  have z := h.data.2.2.1
  have e : allowance r (depth d y w)=0 := by
    unfold allowance
    rw [max_eq_left (by linarith [Nat.cast_nonneg (α:=ℚ) w]),mul_zero]
  rw [e]
  have hr := h.rank
  have hd := h.deg
  have st := h.stop
  have wid := h.wide
  by_cases eq : t=8 ∧ q=12
  · exact h.near (by omega) eq.1 eq.2
  apply h.ordinary
  rcases h.mul with a|a <;> rw [a] at hd
  · by_cases s : q ≤ 11
    · have l := Nat.mul_le_mul_left r s; omega
    have l := Nat.mul_le_mul_left r (show 13≤q by omega)
    omega
  by_cases s : q ≤ 13
  · have l := Nat.mul_le_mul_left r s;omega
  have l := Nat.mul_le_mul_left r (show 14≤q by omega)
  omega
end E612.Odd.Cross.End
