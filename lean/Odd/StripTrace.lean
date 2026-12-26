import Odd.StripGate
import Odd.CrossTrace

/-! A sufficient certificate expressed by affine pieces along a segment.
The witness surface and its subdivision are external data. Theorems in
this file and CrossSurface do not assert that a witness exists. -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {r d x y z p q w L R : ℕ} {a b U V s : ℚ}

def Slope (U V a b : ℚ) : Prop :=
  ∀ {p q w : ℕ}, Allowed U V p q w →
   max ((q:ℚ)-9) 0 ≤
     1600*((p:ℚ)+q+w-27 - (a*((w:ℚ)-q)+b*((q:ℚ)-p)))

theorem Slope.reflect (h : Slope U V a b) : Slope V U (-b) (-a) := by
  intro p q w e
  have E : Allowed U V w q p :=
    ⟨e.last,e.mid,e.prev,by rw [add_comm];exact e.ne,e.two,e.one,by
      have j := e.both
      unfold joint at j ⊢
      rw [add_comm (w:ℚ) p,add_comm U V,max_comm (3*_ * ((w:ℚ)-q)-_)]
      exact j⟩
  linarith only [h E]

def Control (U V a b : ℚ) :=
  Slope U V a b ∨ (66/5 ≤ U+V ∧ a=0 ∧ b=0)

/-- Finite subdivision into closed segments, retaining the control at
the left endpoint even if it is on a seam or a vertex. -/
inductive Trace (P : ℚ → ℚ → ℚ) (x z u v : ℚ) : ℚ → ℚ → Prop
  | piece {l h a b : ℚ} (lo : 0 ≤ l) (ord : l ≤ h) (hi : h ≤ 1)
      (ctl : Control (arc x u l) (arc z v l) a b)
      (tangent : point P x z u v h - point P x z u v l =
        (h-l)*(a*(u-x)+b*(v-z))) : Trace P x z u v l h
  | join {l m h : ℚ} : Trace P x z u v l m → Trace P x z u v m h → Trace P x z u v l h

structure Surface (P : ℚ → ℚ → ℚ) : Prop where
  bound : ∀ {U V}, 0 ≤ U → 0 ≤ V → P U V ≠ 0 →
    8*|P U V| ≤ 14-22/1600-U-V ∧
    8*|P U V| ≤ 27/2-171/16000-U-V/2 ∧
    8*|P U V| ≤ 27/2-171/16000-U/2-V
  trace : ∀ {x z u v}, 0 ≤ x → 0 ≤ z → 0 ≤ u → 0 ≤ v → Trace P x z u v 0 1

namespace Path
variable (h : Path r d L x y z R p q w)
variable (rank : 1600 ≤ r)
include h rank

theorem outside (low : 0 ≤ s) (high : s ≤ 1)
    (out : 66/5 ≤ arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s +
      arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s) :
    0 ≤ cost r 9 p q w := by
  apply h.cheap
  by_contra! no
  obtain ⟨l,u⟩ := h.inside (by omega)
  have a : (x:ℚ)+L ≤ 13*r := by exact_mod_cast l
  have b : (R:ℚ)+z ≤ 13*r := by exact_mod_cast u
  have rr : 1600 ≤ (r:ℚ) := by exact_mod_cast rank
  have nz : 0 < scale r := by unfold scale;linarith
  unfold arc at out
  field_simp at out
  unfold scale at out
  linarith only [out,rr,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_left b low]

theorem derivative (low : 0 ≤ s) (high : s ≤ 1)
    (ctl : Control (arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s)
      (arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s) a b) :
    r*(a*((w:ℚ)-q)+b*((q:ℚ)-p)) ≤ cost r 9 p q w := by
  rcases ctl with ctl|⟨out,rfl,rfl⟩
  · have row := ctl (h.move_at rank low high)
    have rr : 1600 ≤ (r:ℚ) := by exact_mod_cast rank
    have hn : 0 ≤ (p:ℚ)+q+w-27 - (a*((w:ℚ)-q)+b*((q:ℚ)-p)) := by
      linarith only [row,le_max_right ((q:ℚ)-9) 0]
    unfold cost
    push_cast
    linarith only [row,le_max_left ((q:ℚ)-9) 0,mul_le_mul_of_nonneg_right rr hn]
  simpa only [zero_mul,add_zero,mul_zero] using h.outside rank low high out

theorem along {P : ℚ → ℚ → ℚ} {l u : ℚ}
    (tr : Trace P ((x:ℚ)/scale r) ((L:ℚ)/scale r)
      ((R:ℚ)/scale r) ((z:ℚ)/scale r) l u) :
    (r:ℚ)*scale r*(point P (x/scale r) (L/scale r) (R/scale r) (z/scale r) u -
      point P (x/scale r) (L/scale r) (R/scale r) (z/scale r) l) ≤
      (u-l)*cost r 9 p q w := by
  induction tr with
  | @piece l u a b lo ord hi ctl tang =>
    have e : (R:ℚ)+q=x+w := by
      exact_mod_cast (show R+q=x+w by have := h.eq;have := h.right;omega)
    have f : (L:ℚ)+q=z+p := by
      exact_mod_cast (show L+q=z+p by have := h.eq;have := h.left;omega)
    have nz : 0 < scale r := by
      have rr : 1600 ≤ (r:ℚ) := by exact_mod_cast rank
      unfold scale;linarith
    rw [tang]
    apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left (h.derivative rank lo (ord.trans hi) ctl)
      (sub_nonneg.mpr ord))
    field_simp
    rw [show (R:ℚ) = x+w-q by linarith,show (L:ℚ) = z+p-q by linarith]
    ring
  | join _ _ one two => linarith only [one,two]
end Path
end E612.Odd.Cross.Strip
