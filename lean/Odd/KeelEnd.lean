import Odd.KeelTerminal
import Odd.RimeEnd

namespace E612.Odd.Cross.Strip.Keel
set_option maxHeartbeats 4500000
variable {r d L x y z R p q w : ℕ}
def reserve (r : ℕ) (l : ℚ) : ℚ := ((r:ℚ)+1)*r/3*max 0 (l-13)

structure End (r d L x y z R p q w : ℕ) : Prop extends Window r d L x y z R p q w where
  rank : 42 ≤ r
  high : r ≤ 80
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
theorem largeSquare {m u : ℕ} (hr : 42 ≤ r) (big : 128 ≤ m) (small : u+10 ≤ 14*r+m) :
    reserve r m + max ((r:ℚ)^2) (2*r*m) ≤ (m:ℚ)*(g r u m)^2/2 := by
  have rn : (42:ℚ) ≤ r := by exact_mod_cast hr
  have l : (128:ℚ) ≤ m := by exact_mod_cast big
  have un : (u:ℚ)+10 ≤ 14*r+m := by exact_mod_cast small
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (sq_nonneg (g r u m-4*r/5))
  have b := congrArg (fun v => (r:ℚ)*v) (gap_eq r u (by omega : 0 < m))
  have t : (0:ℚ) ≤ r := by positivity
  unfold reserve
  rw [max_eq_right (by linarith)]
  have z : ((r:ℚ)+1)/3*(m-13:ℚ) + max (r:ℚ) (2*m) ≤
      12*r*m/25-4/5*(14*r+m-10) := by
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

theorem ceiling :
    2*reach r d R z ≤ max (2*(p:ℚ)) (p+q)-2 := by
  have s := h.stop
  have hl : (L:ℚ)+x+y=d+p := by exact_mod_cast h.left
  have hh : (x:ℚ)+y+z=d+q := by exact_mod_cast h.eq
  have hr : (y:ℚ)+z+R=d+w := by exact_mod_cast h.right
  have wp : (1:ℚ)≤w := by exact_mod_cast h.last
  have qp : (1:ℚ)≤q := by exact_mod_cast h.mid
  have m := le_max_left (2*(p:ℚ)) (p+q)
  have n := le_max_right (2*(p:ℚ)) (p+q)
  have f : 14*r≤L+x+9 ∨ d≤2*L+x ∨ d≤L+2*x := by unfold lit at s;omega
  unfold reach
  rcases f with i|i|i
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by decide : (0:ℚ)≤2))
    have e : 14*(r:ℚ)≤L+x+9 := by exact_mod_cast i
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by decide : (0:ℚ)≤2))
    have e : (d:ℚ)≤2*L+x := by exact_mod_cast i
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by decide : (0:ℚ)≤2))
  have e : (d:ℚ)≤L+2*x := by exact_mod_cast i
  linarith

theorem bounded (small : max p q < 128) (large : 14 < max p q) :
    reserve r (reach r d R z) ≤ boundary r d x y z p q w := by
  have rank := h.rank
  have high := h.high
  have deg := h.deg
  have out := h.start
  have endeq := h.right
  have eq := h.eq
  have last := h.last
  have bot : 7≤q := by
    have le : y ≤ 2*r*q := le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) h.two) last
    by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q≤6 by omega)
    have := h.data
    omega
  have de : (d:ℚ)=27*r-9 := by
    have : (d:ℚ)+9=27*r := by exact_mod_cast (show d+9=27*r by omega)
    linarith
  obtain ⟨a,b,c,k⟩ := h.data
  have frame : E612.Odd.Keel.Boxes.Frame p q r w x y z (g r x p) (g r y q) (reach r d R z) := by
    refine ⟨by exact_mod_cast rank,by exact_mod_cast high,h.prev,bot,by omega,by omega,large,
      by exact_mod_cast last,?_,by positivity,by positivity,?_,?_,?_,?_,?_,?_,h.ceiling,
      gap_eq r x h.prev,gap_eq r y h.mid,gaps h.prev h.mid h.one,?_⟩
    · exact_mod_cast (show w ≤ 2*max p q by omega)
    · exact_mod_cast (show 13*r≤y by omega)
    · rw [←de];exact_mod_cast c
    · rw [←de];exact_mod_cast eq
    · unfold lit at out
      exact_mod_cast (show 2*x≤27*r+2*q by omega)
    · rw [←de];exact_mod_cast b
    · unfold reach
      apply le_trans (min_le_left _ _)
      have s : (y:ℚ)+z+R=d+w := by exact_mod_cast endeq
      linarith
    · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two), gap_eq r z h.last]
  have f := E612.Odd.Keel.Boxes.terminal frame
  unfold reserve
  apply le_trans f
  unfold boundary bond half full
  rw [de]
  exact le_of_eq (by ring)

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
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h.room 13)) (by positivity)
  by_cases big : 128 ≤ max p q
  · apply le_trans le
    have rest := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
    have err := h.loss
    rcases le_total p q with l|l
    · rw [max_eq_right (by exact_mod_cast l : (p:ℚ)≤q)] at err ⊢
      linarith only [e,rest,err,b,a,f,largeSquare hr (m:=q) (u:=y) (by omega) (by omega)]
    rw [max_eq_left (by exact_mod_cast l : (q:ℚ)≤p)] at err ⊢
    linarith only [e,rest,err,b,f,largeSquare hr (m:=p) (u:=x) (by omega) (by omega)]
  by_cases med : 14 < max p q
  · exact h.bounded (by omega) med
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
    have yy : 2*(y:ℚ)+q ≤ 2*(r:ℚ)*q := by
      rw [mul_assoc]
      exact_mod_cast (show 2*y+q ≤ 2*(r*q) by omega)
    have dd : (d:ℚ) ≤ (y:ℚ)+r*q-w := by
      have v : (d:ℚ)+w ≤ (y:ℚ)+r*q := by exact_mod_cast (show d+w≤y+r*q by omega)
      linarith
    have pos : 1/2 ≤ g r y q := by apply le_of_mul_le_mul_left _ hq;linarith
    have sign : 0 ≤ ((q:ℚ)+2*w)*g r y q + 2*depth d y w := by
      unfold depth
      linarith [mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg (α:=ℚ) w)]
    linarith only [mul_nonneg sign (show 0 ≤ g r y q by linarith)]
  have mx : max (2*(p:ℚ)) (p+q) ≤ 28 := by exact_mod_cast (show max (2*p) (p+q) ≤ 28 by omega)
  have c : reach r d R z ≤ 13 := by linarith only [h.ceiling,mx]
  unfold reserve
  rw [max_eq_left (by linarith only [c]),mul_zero]
  linarith only [e,m,b,a,f]
end End
end E612.Odd.Cross.Strip.Keel
