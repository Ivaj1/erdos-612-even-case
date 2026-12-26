import Odd.AtlasRange
import Odd.AtlasWalk
namespace E612.Odd.Cross.Short
open Strip.Mesh
set_option maxHeartbeats 3200000
variable {m : Params} {r d L x y z R p q w : ℕ} {s a b : ℚ}

theorem err {A B C c K : ℚ} (low : 0 ≤ s) (high : s ≤ 1) (hk : 0 ≤ K) (hr : K ≤ 3*c)
    (test : 0 ≤ 3*c*A + (1-s)*B + s*C) :
    0 ≤ K*A + max 0 (max B C) := by
  by_cases a : 0 ≤ A
  · linarith only [mul_nonneg hk a,le_max_left (0:ℚ) (max B C)]
  have l := mul_le_mul_of_nonneg_left (le_max_left B C) (sub_nonneg.mpr high)
  have m := mul_le_mul_of_nonneg_left (le_max_right B C) low
  linarith only [test,l,m,mul_le_mul_of_nonpos_right hr (not_le.mp a).le,
    le_max_right (0:ℚ) (max B C)]


theorem rank32 (hs : Small m) : 32≤ m.r := by
  rcases hs with rfl|rfl|rfl <;> decide

namespace Path
variable (h : Path m r d L x y z R p q w)
include h
theorem nz : 0<scale r := by
  have v : (32:ℚ)≤r := by exact_mod_cast (rank32 h.shape).trans h.rank
  unfold scale;linarith
theorem move_at (low : 0 ≤ s) (high : s ≤ 1) :
    Strip.Mesh.Pass m (loc (arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s)
      (arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s)) p q w := by
  have hr : (Strip.Mesh.H m:ℚ) ≤ 3*scale r := by
    have rr : (m.r:ℚ)≤r := by exact_mod_cast h.rank
    have hh : 1≤3*m.r := by have := rank32 h.shape;omega
    unfold H scale;rw [Nat.cast_sub hh];push_cast;linarith
  have nz := h.nz
  let U := arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s
  let V := arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s
  have A : scale r*U = x+s*((w:ℚ)-q) := by
    have e : (R:ℚ)+q = x+w := by
      exact_mod_cast (show R+q=x+w by have := h.eq;have := h.right;omega)
    unfold U arc
    field_simp
    linarith only [congrArg (fun u => s*u) e]
  have B : scale r*V = z+(1-s)*((p:ℚ)-q) := by
    have e : (L:ℚ)+q = z+p := by
      exact_mod_cast (show L+q=z+p by have := h.eq;have := h.left;omega)
    unfold V arc
    field_simp
    linarith only [e,congrArg (fun u => s*u) e]
  have H : scale r*U+scale r*V+y=3*m.t*scale r+(1-s)*p+s*w := by
    have e : (x:ℚ)+y+z+m.t=3*m.t*(r:ℚ)+q := by
      exact_mod_cast (show x+y+z+m.t=3*m.t*r+q by have := h.eq;have := h.basics.1;omega)
    rw [A,B]
    unfold scale;linarith only [e]
  have a : (x:ℚ)*q+y*p ≤ 2*r*(p:ℚ)*q := by exact_mod_cast h.one
  have b : (y:ℚ)*w+z*q ≤ 2*r*(q:ℚ)*w := by exact_mod_cast h.two
  have c : (r:ℚ) = scale r + 1/3 := by unfold scale;ring
  refine ⟨h.prev,h.basics.2.2.2.1,h.last,h.omit_equal,?_,?_,?_⟩
  · simp only [G,e1,loc]
    apply err low high (by positivity) hr
    change 0 ≤ 3*scale r*((p:ℚ)*(U+V+2*q-3*m.t)-q*U)+_+_
    linarith only [a,congrArg (fun v => (q:ℚ)*v) A,congrArg (fun v => (p:ℚ)*v) H,
      congrArg (fun v => (p:ℚ)*q*v) c]
  · simp only [G,e1,loc]
    apply err (sub_nonneg.mpr high) (show 1-s ≤ 1 by linarith) (by positivity) hr
    change 0 ≤ 3*scale r*((w:ℚ)*(V+U+2*q-3*m.t)-q*V)+_+_
    linarith only [b,congrArg (fun v => (q:ℚ)*v) B,congrArg (fun v => (w:ℚ)*v) H,
      congrArg (fun v => (w:ℚ)*q*v) c]
  · simp only [J,e3,loc]
    apply err low high (by positivity) hr
    change 0 ≤ 3*scale r*(((p:ℚ)+w)*(U+V+2*q-3*m.t)-q*(U+V))+_+_
    linarith only [a,b,congrArg (fun v => (q:ℚ)*v) A,congrArg (fun v => (q:ℚ)*v) B,
      congrArg (fun v => ((p:ℚ)+w)*v) H,congrArg (fun v => ((p:ℚ)+w)*q*v) c]

theorem outside (low : 0 ≤ s) (high : s ≤ 1)
    (out : cut m ≤ arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s +
      arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s) :
    0 ≤ cost r m.t p q w := by
  apply h.cheap
  by_contra! no
  obtain ⟨l,u⟩ := h.inside no
  have nz := h.nz
  unfold arc at out
  field_simp at out
  rcases low.eq_or_lt with e|e
  · rw [←e] at out;linarith
  linarith only [out,mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr high),
    mul_lt_mul_of_pos_left u e]

theorem derivative (low : 0 ≤ s) (high : s ≤ 1)
    (ctl : guard m (loc (arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s)
      (arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s)) a b) :
    r*(a*((w:ℚ)-q)+b*((q:ℚ)-p)) ≤ cost r m.t p q w := by
  rcases ctl with ctl|⟨out,rfl,rfl⟩
  · have row := ctl (h.move_at low high)
    have rr : (m.r:ℚ) ≤ r := by exact_mod_cast h.rank
    have hm : 0<(m.r:ℚ) := by
      exact_mod_cast (show 0 < m.r by have := rank32 h.shape;omega)
    have hn : 0 ≤ (p:ℚ)+q+w-3*m.t - (a*((w:ℚ)-q)+b*((q:ℚ)-p)) := by
      apply nonneg_of_mul_nonneg_right _ hm
      linarith only [row,le_max_right ((q:ℚ)-m.t) 0]
    unfold cost
    linarith only [row,le_max_left ((q:ℚ)-m.t) 0,mul_le_mul_of_nonneg_right rr hn]
  simpa only [zero_mul,add_zero,mul_zero] using h.outside low high out

theorem along {P : ℚ → ℚ → ℚ} {l u : ℚ}
    (tr : Walk m P ((x:ℚ)/scale r) ((L:ℚ)/scale r)
      ((R:ℚ)/scale r) ((z:ℚ)/scale r) l u) :
    (r:ℚ)*scale r*(point P (x/scale r) (L/scale r) (R/scale r) (z/scale r) u -
      point P (x/scale r) (L/scale r) (R/scale r) (z/scale r) l) ≤
      (u-l)*cost r m.t p q w := by
  induction tr with
  | @piece l u a b lo ord hi ctl tang =>
    have e : (R:ℚ)+q=x+w := by
      exact_mod_cast (show R+q=x+w by have := h.eq;have := h.right;omega)
    have f : (L:ℚ)+q=z+p := by
      exact_mod_cast (show L+q=z+p by have := h.eq;have := h.left;omega)
    have nz := h.nz
    rw [tang]
    apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left (h.derivative lo (ord.trans hi) ctl)
      (sub_nonneg.mpr ord))
    field_simp
    rw [show (R:ℚ) = x+w-q by linarith,show (L:ℚ) = z+p-q by linarith]
    ring
  | join _ _ one two => linarith only [one,two]
end Path
end E612.Odd.Cross.Short
