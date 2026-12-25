import Odd.Tripod
import Odd.PeakAlgebra

/-! Every negative period needs a high-cap layer next to a light pair,
even if all other caps are unrestricted. -/
namespace E612.Odd.Scalar
variable {r t k n d U : ℕ} {a u : ℕ → ℕ}

theorem Word.scale (h : Word k d n a u) (r i : ℕ) :
    (u i:ℚ)*((r:ℚ)-gap r a u i)=a i := by
  have pos : (0:ℚ) < u i := by exact_mod_cast h.full i
  unfold gap
  rw [sub_sub_cancel,mul_div_cancel₀ _ pos.ne']

theorem Word.gap_lt (h : Word k d n a u) (r i : ℕ) : gap r a u i < r := by
  have x : (0:ℚ) < a i := by exact_mod_cast h.live i
  have v : (0:ℚ) < u i := by exact_mod_cast h.full i
  exact sub_lt_self _ (div_pos x v)

theorem Word.flank (h : Word (2*r) d n a u) {i j : ℕ}
    (cap : u i ≤ U) (joint : 0 ≤ gap r a u i + gap r a u j)
    {b : ℚ} (z : (U:ℚ)*(r+b) ≤ a i) :
    Flank r U b (u j) (gap r a u j) (u i) (-gap r a u i) := by
  have e := h.scale r i
  refine ⟨?_,?_,?_,h.gap_lt _ _,by linarith,by linarith⟩
  · exact_mod_cast h.full j
  · exact_mod_cast h.full i
  · exact_mod_cast cap

set_option maxHeartbeats 2400000 in
theorem Word.peak_cost (h : Word (2*r) d n a u) (i : ℕ)
    (lo : 0 < U) (hi : U ≤ 16) (dd : 2*r*U ≤ d) (e : small d a (i+1))
    (p : u i ≤ U) (q : u (i+3) ≤ U) :
    0 ≤ charge r d a u i + charge r d a u (i+1) + charge r d a u (i+2) := by
  have ep : 2*((a (i+1):ℚ)+a (i+2)) < d := by exact_mod_cast e
  have vr : (0:ℚ) ≤ r := by positivity
  have vu : (0:ℚ) < U := by exact_mod_cast lo
  have lim : (U:ℚ) ≤ 16 := by exact_mod_cast hi
  have span : (2:ℚ)*r*U ≤ d := by exact_mod_cast dd
  let b : ℚ := ((d:ℚ)-2*(a (i+1)+a (i+2):ℚ))/(2*U)
  have eq : (d:ℚ) = 2*((a (i+1):ℚ)+a (i+2))+2*U*b := by
    unfold b;rw [mul_div_cancel₀ _ (by positivity : 2*(U:ℚ) ≠ 0)];ring
  have bp : 0 ≤ b := div_nonneg (sub_nonneg.mpr ep.le) (by positivity)
  have l : (d:ℚ) < (a i:ℚ)+a (i+1)+a (i+2) := by
    exact_mod_cast (show d < a i+a (i+1)+a (i+2) by rw [h.eq];exact Nat.lt_add_of_pos_right (h.full _))
  have f : (d:ℚ) < (a (i+1):ℚ)+a (i+2)+a (i+3) := by
    exact_mod_cast (show d < a (i+1)+a (i+2)+a (i+3) by
      have e : a (i+1)+a (i+2)+a (i+3)=d+u (i+2) := h.eq (i+1)
      rw [e];exact Nat.lt_add_of_pos_right (h.full _))
  have L := h.flank p (h.joint i) (b:=b) (by linarith only [l,eq,span])
  have R := h.flank q (by rw [add_comm];exact h.joint (i+2) : 0 ≤ gap r a u (i+3)+gap r a u (i+2))
    (b:=b) (by linarith only [f,eq,span])
  have need : U < u (i+1)+u (i+2) := by
    have left := L.high vr bp
    have right := R.high vr bp
    have pos : 0 < (r:ℚ)-b := sub_pos.mpr (left.trans_lt (L.joint.trans_lt L.live))
    have total : (U:ℚ)*((r:ℚ)-b) ≤ (a (i+1):ℚ)+a (i+2) := by linarith only [eq,span]
    have tight : (U:ℚ) < (u (i+1):ℚ)+u (i+2) := by
      apply lt_of_mul_lt_mul_right _ pos.le
      have aux : (U:ℚ)*(r+b) < a i := by linarith only [l,eq,span]
      have lt : b < -gap r a u i := by
        apply lt_of_mul_lt_mul_left _ L.outside.le
        linarith only [mul_le_mul_of_nonneg_right L.bound (add_nonneg vr bp),h.scale r i,aux]
      linarith only [mul_lt_mul_of_pos_left (lt.trans_le L.joint) (show (0:ℚ)<u (i+1) by exact_mod_cast h.full _),
        mul_le_mul_of_nonneg_left (right.trans R.joint) (show (0:ℚ)≤u (i+2) by positivity),
        h.scale r (i+1),h.scale r (i+2),total]
    exact_mod_cast tight
  have gap' : (U:ℚ)+1 ≤ (u (i+1):ℚ)+u (i+2) := by exact_mod_cast need
  have x := L.absorb vr lim bp (c:=weight d a i)
    (by unfold weight; linarith only [eq,l,Nat.cast_nonneg (α:=ℚ) (a (i+1))])
  have y := R.absorb vr lim bp (c:=weight d a (i+2))
    (by unfold weight; linarith only [eq,f,Nat.cast_nonneg (α:=ℚ) (a (i+2))])
  have mid : weight d a (i+1) = -(2*U*b) := by unfold weight;linarith only [eq]
  unfold charge loss square
  rw [mid]
  linarith only [x,y,mul_le_mul_of_nonneg_right gap' (sq_nonneg b)]

theorem Word.peak (h : Word (2*r) d n a u) (hr : 2 ≤ r)
    (hd : d=t*(3*r-1)) (bad : failed r t n a)
    (lo : 0 < U) (hi : U ≤ 16) (dd : 2*r*U ≤ d) :
    ∃ i < n, small d a (i+1) ∧ (U < u i ∨ U < u (i+3)) := by
  obtain ⟨i,hi',lit,neg⟩ := h.group hr hd bad
  refine ⟨i,hi',lit,?_⟩
  by_contra! no
  exact neg.not_ge (h.peak_cost i lo hi dd lit no.1 no.2)

end E612.Odd.Scalar
