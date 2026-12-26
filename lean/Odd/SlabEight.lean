import Odd.AtlasLocal

/-! Improved endpoint reserve for the short case. Keep one unit of
outgoing excess, and bound the quadratic term separately above and
below 40. Applies simultaneously to multipliers 6, 7 and 8. -/
namespace E612.Odd.Cross.Short
set_option maxHeartbeats 4500000

def credit (r : ℕ) (l : ℚ) := ((r:ℚ)+1)*r/4*max 0 (l-27/2)
def room22 (r d x L : ℕ) := credit r ((d:ℚ)/2-x-L)
namespace End
variable {r d t x y z p q w : ℕ} (h : End r t d x y z p q w)
include h

theorem extra (hi : 80 ≤ r) :
    credit r (depth d y w) ≤ boundary r d x y z p q w := by
  have rn : (80:ℚ)≤r := by exact_mod_cast hi
  have hw : (1:ℚ) ≤ w := by exact_mod_cast h.last
  by_cases big : 29/2 ≤ depth d y w+w
  swap
  · unfold credit
    rw [max_eq_left (by linarith),mul_zero]
    apply le_trans _ h.pay
    unfold reserve
    positivity
  obtain ⟨rr,L,U,D⟩ := h.data
  have s : (x:ℚ)+y+z=d+q := by exact_mod_cast h.eq
  have A := gap_eq r x h.prev
  have B := gap_eq r y h.mid
  have q₀ : (0:ℚ)<q := by exact_mod_cast h.mid
  have b : (y:ℚ)≤2*r*q := by
    have m := h.two
    have g : y≤2*r*q := Nat.le_of_mul_le_mul_right (by omega) h.last
    exact_mod_cast g
  have m : depth d y w ≤ ((r:ℚ)+1)*q := by
    unfold depth;linarith [Nat.cast_nonneg (α:=ℚ) x,Nat.cast_nonneg (α:=ℚ) z,
      Nat.cast_nonneg (α:=ℚ) w]
  have e : -(2/3)*((r:ℚ)+1)*depth d y w ≤ 3*q*(g r y q)^2/2+2*depth d y w*g r y q := by
    apply le_of_mul_le_mul_left _ q₀
    linarith only [sq_nonneg (3*q*g r y q+2*depth d y w),mul_le_mul_of_nonneg_right m L.le]
  have k : max 0 (depth d y w-27/2) ≤ depth d y w+w-29/2 :=
    max_le (by linarith) (by linarith)
  unfold credit
  apply le_trans (mul_le_mul_of_nonneg_left k (by positivity))
  apply le_trans _ h.bound
  let u := depth d y w+w
  have u₀ : 29/2 ≤ u := big
  have H : u=(y:ℚ)-d/2 := by unfold u depth;ring
  have h₀ : 0≤(r:ℚ) := by positivity
  have uP : 0 ≤ u := by linarith
  have wu : depth d y w ≤ u := by unfold u;linarith
  have k₁ : ((r:ℚ)+1)*r/4 ≤ 81/320*(r:ℚ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left rn h₀]
  have r2 := mul_le_mul_of_nonneg_left rn h₀
  have rs : (6400:ℚ)≤(r:ℚ)^2 := by linarith
  have c := mul_le_mul_of_nonneg_right k₁ (sub_nonneg.mpr u₀)
  change (↑r+1)*r/4*(u-29/2) ≤ _
  by_cases a : (q:ℚ)≤u
  · have x₁ : (x:ℚ)≤12*r := by linarith [Nat.cast_nonneg (α:=ℚ) z]
    have E := congrArg (fun k => (r:ℚ)*k) A
    have ur : u ≤ (p:ℚ) := U
    have T := mul_le_mul_of_nonneg_left ur (sq_nonneg (r:ℚ))
    have J := mul_le_mul_of_nonneg_left x₁ h₀
    by_cases low : u≤40
    · have e' : -(80/3)*u ≤ 3*q*(g r y q)^2/2+2*depth d y w*g r y q := by
        have qt : (1:ℚ) ≤ q := by exact_mod_cast h.mid
        linarith only [mul_nonneg (sub_nonneg.mpr qt) (sq_nonneg (g r y q)),
          sq_nonneg (3*g r y q+2*depth d y w),mul_le_mul wu (wu.trans low) L.le uP]
      have X := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p-607/2000*r))
      linarith only [X,T,J,E,c,e',mul_le_mul_of_nonneg_right rs uP,
        mul_le_mul_of_nonneg_left u₀ (sq_nonneg (r:ℚ)),sq_nonneg (r:ℚ)]
    have X := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p-8/25*r))
    have k₂ : (2/3)*((r:ℚ)+1) ≤ 27/3200*(r:ℚ)^2 := by
      linarith only [rn,r2]
    have g := mul_le_mul_of_nonneg_left wu (by positivity : (0:ℚ)≤2/3*(r+1))
    linarith only [X,T,J,E,c,e,mul_le_mul_of_nonneg_right k₂ uP,g,
      mul_le_mul_of_nonneg_left (le_of_not_ge low) (sq_nonneg (r:ℚ)),sq_nonneg (r:ℚ)]
  · have q₁ : 29/2≤(q:ℚ) := by linarith
    have y₁ : (y:ℚ)≤12*r+q := by linarith
    have gy : 0≤g r y q := by
      apply nonneg_of_mul_nonneg_right _ q₀
      linarith only [q₁,B,y₁,mul_le_mul_of_nonneg_right rn (sub_nonneg.mpr q₁),rn]
    have Q := mul_le_mul_of_nonneg_left q₁ (sq_nonneg (r:ℚ))
    have R := mul_le_mul_of_nonneg_left r2 q₀.le
    linarith only [c,mul_le_mul_of_nonneg_left (le_of_not_ge a) (sq_nonneg (r:ℚ)),Q,R,
      mul_nonneg L.le gy,mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p)),
      mul_nonneg q₀.le (sq_nonneg (g r y q-(r:ℚ)/10)),
      mul_le_mul_of_nonneg_left y₁ h₀,congrArg (fun k => (r:ℚ)*k) B,sq_nonneg (r:ℚ)]

end End
end E612.Odd.Cross.Short
