import Odd.LightPairs

/-! A local estimate for the flank of a light pair. U bounds the cap of
the outside layer only. The cap of the inside layer can be arbitrary. -/
namespace E612.Odd.Scalar

structure Flank (r U b p g P H : ℚ) : Prop where
  inside : 1 ≤ p
  outside : 0 < P
  bound : P ≤ U
  live : g < r
  joint : H ≤ g
  peak : U*(r+b) ≤ P*(r+H)

namespace Flank
variable {r U b p g P H : ℚ} (h : Flank r U b p g P H)

include h in
theorem high (rp : 0 ≤ r) (bp : 0 ≤ b) : b ≤ H := by
  have v := mul_le_mul_of_nonneg_right h.bound (add_nonneg rp bp)
  exact le_of_mul_le_mul_left (show P*b ≤ P*H by linarith only [v,h.peak]) h.outside

theorem quad {v : ℚ} (up : 0 ≤ U) (u : U ≤ 16) (bp : 0 ≤ b) (vp : 0 ≤ v)
    (hp : 1 ≤ p) :
    (2*p-U-1)*b^2 ≤ (2*p+U/2)*(b+v)^2 - 3*U*b*(b+v)/2 := by
  linarith only [mul_nonneg up (sq_nonneg (v-b/4)),
    mul_nonneg (show 0 ≤ 1-U/32 by linarith) (sq_nonneg b),
    mul_nonneg (show 0 ≤ 4*p-U/4 by linarith) (mul_nonneg bp vp),
    mul_nonneg (show 0 ≤ p by linarith) (sq_nonneg v)]

include h in
theorem absorb (rp : 0 ≤ r) (up : U ≤ 16) (bp : 0 ≤ b) {c : ℚ} (cp : 2*U*b ≤ c) :
    (2*p-U-1)*b^2 ≤
      P*H^2 + c*(g-H) + 2*p*g^2 - 2*U*b*g := by
  have low := h.high rp bp
  have hp := bp.trans low
  have upos := (h.outside.le.trans h.bound)
  have q := quad upos up bp (sub_nonneg.mpr low) h.inside
  rw [add_sub_cancel] at q
  have z := mul_le_mul_of_nonneg_right h.bound (sub_nonneg.mpr (h.joint.trans h.live.le))
  have z' : U*(b+H) ≤ 2*P*H := by linarith only [h.peak,z]
  have gv := mul_nonneg (sub_nonneg.mpr h.joint) (add_nonneg (hp.trans h.joint) hp)
  linarith only [q,mul_le_mul_of_nonneg_right z' hp,
    mul_le_mul_of_nonneg_right cp (sub_nonneg.mpr h.joint),
    mul_nonneg (show 0 ≤ p by linarith [h.inside]) gv]

end Flank
end E612.Odd.Scalar
