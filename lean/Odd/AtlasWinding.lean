import Odd.AtlasPlane
/-! An integer-valued ray crossing count. On each oriented triangle the
count at a point off the three supporting lines is its interior indicator.
The line defining the ray may pass through a vertex. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 3200000
def rise (x y d : ℚ) : ℚ := if x≤0 ∧ 0<y ∧ 0<d then 1 else 0
def jump (x y d : ℚ) : ℚ := rise x y d - rise y x (-d)
def wind (h : V → ℚ) (p a b : V) := jump (h a) (h b) (turn a b p)

theorem wind_flip (h : V → ℚ) (p a b : V) : wind h p b a = -wind h p a b := by
  simp only [wind,jump,flip_side a b p,neg_neg];ring

theorem wind_same (h : V → ℚ) {p q a b : V} (hp : 0<turn a b p) (hq : 0<turn a b q) :
    wind h p a b=wind h q a b := by
  simp [wind,jump,rise,hp,hq,not_lt.mpr hp.le,not_lt.mpr hq.le]

private theorem cross_aux {x y z a b c : ℚ} (A : a≠0) (B : b≠0) (C : c≠0) (d : 0<a+b+c)
    (e : a*z+b*x+c*y=0) (X : x≤0) (Y : 0<y) :
    jump x y a + jump y z b + jump z x c =
      if 0<a ∧ 0<b ∧ 0<c then 1 else 0 := by
  have nY := not_le.mpr Y
  have nX := not_lt.mpr X
  rcases le_or_gt z 0 with Z|Z
  · have nZ := not_lt.mpr Z
    rcases A.lt_or_gt with u|u <;> rcases B.lt_or_gt with v|v <;> rcases C.lt_or_gt with w|w <;>
      simp only [jump,rise,nX,nY,nZ,X,Y,Z,neg_pos, u,v,w, not_lt.mpr u.le, not_lt.mpr v.le,
        not_lt.mpr w.le, and_false, and_true, ite_false,ite_true] <;> norm_num
    · linarith only [u,v,w,d]
    · linarith only [e,mul_nonneg_of_nonpos_of_nonpos u.le Z,
        mul_nonneg_of_nonpos_of_nonpos v.le X,mul_pos w Y]
    · linarith only [e,mul_nonpos_of_nonneg_of_nonpos u.le Z,
        mul_nonpos_of_nonneg_of_nonpos v.le X,mul_neg_of_neg_of_pos w Y]
  · have nZ := not_le.mpr Z
    rcases A.lt_or_gt with u|u <;> rcases B.lt_or_gt with v|v <;> rcases C.lt_or_gt with w|w <;>
      simp only [jump,rise,nX,nY,nZ,X,Y,Z,neg_pos, u,v,w, not_lt.mpr u.le, not_lt.mpr v.le,
        not_lt.mpr w.le, and_false, and_true, ite_false,ite_true] <;> norm_num
    · linarith only [u,v,w,d]
    · linarith only [e,mul_neg_of_neg_of_pos u Z,
        mul_nonpos_of_nonneg_of_nonpos v.le X,mul_neg_of_neg_of_pos w Y]
    · linarith only [e,mul_pos u Z,mul_nonneg_of_nonpos_of_nonpos v.le X,mul_pos w Y]

private theorem cross_count {x y z a b c : ℚ} (A : a≠0) (B : b≠0) (C : c≠0) (d : 0<a+b+c)
    (e : a*z+b*x+c*y=0) (nz : x=0 → y=0 → z=0 → False) :
    jump x y a + jump y z b + jump z x c =
      if 0<a ∧ 0<b ∧ 0<c then 1 else 0 := by
  have rot : x≤0 → 0<y → _ := cross_aux A B C d e
  have rot₂ (hy : y≤0) (hz : 0<z) := cross_aux B C A (by linarith) (by linarith : b*x+c*y+a*z=0) hy hz
  have rot₃ (hz : z≤0) (hx : 0<x) := cross_aux C A B (by linarith) (by linarith : c*y+a*z+b*x=0) hz hx
  have r₂ (hy : y≤0) (hz : 0<z) :
      jump x y a + jump y z b + jump z x c = if 0<a ∧ 0<b ∧ 0<c then 1 else 0 := by
    rw [show ∀ a b c : ℚ, a+b+c=b+c+a by intros;ring, rot₂ hy hz]
    simp only [and_comm,and_left_comm]
  have r₃ (hz : z≤0) (hx : 0<x) :
      jump x y a + jump y z b + jump z x c = if 0<a ∧ 0<b ∧ 0<c then 1 else 0 := by
    rw [show ∀ a b c : ℚ, a+b+c=c+a+b by intros;ring,rot₃ hz hx]
    simp only [and_comm,and_assoc]
  rcases le_or_gt x 0 with X|X <;> rcases le_or_gt y 0 with Y|Y <;> rcases le_or_gt z 0 with Z|Z
  · have bad : ¬(0<a ∧ 0<b ∧ 0<c) := by
      rintro ⟨i,j,k⟩
      have u := mul_nonpos_of_nonneg_of_nonpos i.le Z
      have v := mul_nonpos_of_nonneg_of_nonpos j.le X
      have w := mul_nonpos_of_nonneg_of_nonpos k.le Y
      exact nz ((mul_eq_zero.mp (show b*x=0 by linarith)).resolve_left B)
        ((mul_eq_zero.mp (show c*y=0 by linarith)).resolve_left C)
        ((mul_eq_zero.mp (show a*z=0 by linarith)).resolve_left A)
    simp [bad,rise,jump,not_lt.mpr X,not_lt.mpr Y,not_lt.mpr Z]
  · exact r₂ Y Z
  · exact rot X Y
  · exact rot X Y
  · exact r₃ Z X
  · exact r₂ Y Z
  · exact r₃ Z X
  · have bad : ¬(0<a ∧ 0<b ∧ 0<c) := by
      rintro ⟨i,j,k⟩
      linarith only [e,mul_pos i Z,mul_pos j X,mul_pos k Y]
    simp [bad,rise,jump,not_le.mpr X,not_le.mpr Y,not_le.mpr Z]

def off (f : T) (p : V) := turn f.a f.b p ≠ 0 ∧ turn f.b f.c p ≠ 0 ∧ turn f.c f.a p ≠ 0

def ray (p : V) (x z : ℚ) (a : V) := x*(a.x-p.x)+z*(a.z-p.z)

theorem count_one {p : V} {f : T} (hf : f.pos) (hp : off f p)
    {x z : ℚ} (nz : x≠0 ∨ z≠0) :
    wind (ray p x z) p f.a f.b + wind (ray p x z) p f.b f.c + wind (ray p x z) p f.c f.a =
      if f.core p then 1 else 0 := by
  change _ = if 0<turn f.a f.b p ∧ 0<turn f.b f.c p ∧ 0<turn f.c f.a p then _ else _
  refine cross_count hp.1 hp.2.1 hp.2.2 ?_ ?_ ?_
  · unfold T.pos T.D turn at hf; unfold turn; linarith only [hf]
  · simp only [ray,turn];ring
  intro u v w
  have X : x*f.D=0 := by
    simp only [ray,T.D,turn] at *
    linear_combination (f.b.z-f.c.z)*u + (f.c.z-f.a.z)*v + (f.a.z-f.b.z)*w
  have Z : z*f.D=0 := by
    simp only [ray,T.D,turn] at *
    linear_combination (f.c.x-f.b.x)*u + (f.a.x-f.c.x)*v + (f.b.x-f.a.x)*w
  rcases nz with nx|nz
  · exact mul_ne_zero nx hf.ne' X
  exact mul_ne_zero nz hf.ne' Z
end E612.Odd.Cross.Strip.Mesh
