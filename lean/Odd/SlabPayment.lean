import Odd.SlabBalance

/-! Keep the outgoing excess at all three walls. At unit excess
we use the additional square, otherwise the previous shared payment
suffices. The two one-sided estimates can be used at either end. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {r d L x y z R p q w : ℕ}

def credit22 (r d x z : ℕ) : ℚ := ((r:ℚ)+1)*r/4 *
  max 0 (min (14*(r:ℚ)-25-x-z) (min (((d:ℚ)-2*x-z-26)/2) (((d:ℚ)-x-2*z-26)/2)))

theorem credit22_flip : credit22 r d x z = credit22 r d z x := by
  unfold credit22
  rw [show 14*(r:ℚ)-25-x-z=14*(r:ℚ)-25-z-x by ring,
    min_comm (((d:ℚ)-2*x-z-26)/2)]
  congr 4 <;> ring

namespace End
variable (h : End r d L x y z R p q w)
include h
theorem closing : credit22 r d R z ≤ reserve r (max (p:ℚ) (((p:ℚ)+q+(if w=1 then 6 else 5))/2)) := by
  have stop := h.stop
  have left := h.left
  have mid := h.eq
  have right := h.right
  have wide := h.data.1
  have wt := h.last
  have qe : 7 ≤ q := by
    have ub : y ≤ 2*r*q := Nat.le_of_mul_le_mul_right (by have := h.two; omega) h.last
    by_contra! no
    have := Nat.mul_le_mul_left (2*r) (show q ≤ 6 by omega)
    omega
  unfold lit at stop
  unfold credit22 reserve
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le_max le_rfl
  have a := le_max_left (p:ℚ) (((p:ℚ)+q+(if w=1 then 6 else 5))/2)
  have b := le_max_right (p:ℚ) (((p:ℚ)+q+(if w=1 then 6 else 5))/2)
  rw [min_le_iff,min_le_iff]
  by_cases u : 14*r ≤ L+x+9
  · have eq : 14*(r:ℚ) ≤ R+z+p+8 := by exact_mod_cast (show 14*r≤R+z+p+8 by omega)
    exact .inl (by linarith)
  by_cases v : d≤2*x+L
  · split_ifs at b ⊢ with unit
    · have eq : (d:ℚ)+2 ≤ 2*R+z+p+q := by exact_mod_cast (show d+2≤2*R+z+p+q by omega)
      exact .inr (.inl (by linarith))
    have eq : (d:ℚ)+4 ≤ 2*R+z+p+q := by exact_mod_cast (show d+4≤2*R+z+p+q by omega)
    exact .inr (.inl (by linarith))
  have eq : (d:ℚ)+8 ≤ R+2*z+2*p := by exact_mod_cast (show d+8≤R+2*z+2*p by omega)
  exact .inr (.inr (by linarith))

theorem funded (rank : 400≤r) : credit22 r d R z ≤ boundary r d x y z p q w := by
  apply le_trans h.closing
  by_cases big : 100 ≤ p+q
  · apply le_trans _ h.coarse
    have rn : 193 ≤ (r:ℚ) := by exact_mod_cast h.rank
    have sum : (100:ℚ) ≤ p+q := by exact_mod_cast big
    have dd : (d:ℚ) ≤ 27*r := by
      exact_mod_cast (show d ≤ 27*r by have := h.deg;omega)
    have cap : max 0 (max (p:ℚ) (((p:ℚ)+q+(if w=1 then 6 else 5))/2)-17) ≤ (p:ℚ)+q-17 := by
      rw [max_le_iff,sub_le_iff_le_add,max_le_iff]
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α:=ℚ) q],by split_ifs <;> linarith⟩
    unfold reserve
    apply le_trans (mul_le_mul_of_nonneg_left cap (by positivity))
    have v : ((r:ℚ)+1)/4*((p:ℚ)+q-17) ≤ ((p:ℚ)+q)*r/2-(d+q)-r-2*p := by
      linarith only [rn,dd,sum,Nat.cast_nonneg (α:=ℚ) q,
        mul_le_mul_of_nonneg_right rn (sub_nonneg.mpr sum)]
    linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℚ) r)]
  rcases max_choice (p:ℚ) (((p:ℚ)+q+(if w=1 then 6 else 5))/2) with e|e <;> rw [e]
  · have xx : x ≤ 14*r := by
      have s := h.start
      unfold lit at s
      have := h.right
      have := h.rank
      have := h.deg
      have := h.eq
      omega
    have u := h.margin (by omega)
    have v := square h.rank h.prev xx
    have w₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
    split_ifs at u <;> linarith only [u,v,w₁,sq_nonneg (r:ℚ)]
  split_ifs with unit
  · exact h.joint (by omega) unit rank
  exact h.shared (by omega)
end End
end E612.Odd.Cross.Strip
