import Odd.CrossRange
/-! Every point on a normalized move satisfies three closed half-plane
conditions. The interpolation errors are bounded at the two endpoints.
The third inequality is derived before replacing the errors by bounds. -/
namespace E612.Odd.Cross
set_option maxHeartbeats 4800000
variable {r d x y z p q w L R : ℕ} {s : ℚ}

def scale (r : ℕ) : ℚ := (r:ℚ)-1/3

def arc (a b s : ℚ) := (1-s)*a+s*b

def gate (U V P Q W : ℚ) :=
  0 ≤ 578*(P*(U+V+2*Q-24)-Q*U) + max 0 (max (P*(2*Q-3*P)) (2*P*Q-3*Q^2+3*W*(Q-P)))

def joint (U V P Q W : ℚ) :=
  0 ≤ 578*((P+W)*(U+V+2*Q-24)-Q*(U+V)) +
    max 0 (max (3*(Q-(P+W))*(P-Q)-(P+W)*Q) (3*(Q-(P+W))*(W-Q)-(P+W)*Q))

structure Allowed (U V : ℚ) (p q w : ℕ) : Prop where
  prev : 1 ≤ p
  mid : 6 ≤ q
  last : 1 ≤ w
  ne : p+w=q → 12<q
  one : gate U V p q w
  two : gate V U w q p
  both : joint U V p q w

theorem err {A B C c : ℚ} (low : 0 ≤ s) (high : s ≤ 1) (hr : 578 ≤ 3*c)
    (test : 0 ≤ 3*c*A + (1-s)*B + s*C) :
    0 ≤ 578*A + max 0 (max B C) := by
  by_cases a : 0 ≤ A
  · linarith only [a,le_max_left (0:ℚ) (max B C)]
  have l := mul_le_mul_of_nonneg_left (le_max_left B C) (sub_nonneg.mpr high)
  have m := mul_le_mul_of_nonneg_left (le_max_right B C) low
  linarith only [test,l,m,mul_le_mul_of_nonpos_right hr (not_le.mp a).le,
    le_max_right (0:ℚ) (max B C)]

namespace Eight
variable (h : Eight r d L x y z R p q w)
include h

theorem move_at (low : 0 ≤ s) (high : s ≤ 1) :
    Allowed (arc ((x:ℚ)/scale r) ((R:ℚ)/scale r) s)
      (arc ((L:ℚ)/scale r) ((z:ℚ)/scale r) s) p q w := by
  have rr : 193 ≤ (r:ℚ) := by exact_mod_cast h.rank
  have hr : 578 ≤ 3*scale r := by unfold scale;linarith
  have nz : 0 < scale r := by linarith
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
  have H : scale r*U+scale r*V+y=24*scale r+(1-s)*p+s*w := by
    have e : (x:ℚ)+y+z+8=24*r+q := by
      exact_mod_cast (show x+y+z+8=24*r+q by have := h.eq;have := h.basics.1;omega)
    rw [A,B]
    unfold scale;linarith only [e]
  have a : (x:ℚ)*q+y*p ≤ 2*r*(p:ℚ)*q := by exact_mod_cast h.one
  have b : (y:ℚ)*w+z*q ≤ 2*r*(q:ℚ)*w := by exact_mod_cast h.two
  have c : (r:ℚ) = scale r + 1/3 := by unfold scale;ring
  refine ⟨h.prev,h.basics.2.2.2.1,h.last,h.omit_equal,?_,?_,?_⟩
  · apply err low high hr
    change 0 ≤ 3*scale r*((p:ℚ)*(U+V+2*q-24)-q*U)+_+_
    linarith only [a,congrArg (fun v => (q:ℚ)*v) A,congrArg (fun v => (p:ℚ)*v) H,
      congrArg (fun v => (p:ℚ)*q*v) c]
  · apply err (sub_nonneg.mpr high) (show 1-s ≤ 1 by linarith) hr
    change 0 ≤ 3*scale r*((w:ℚ)*(V+U+2*q-24)-q*V)+_+_
    linarith only [b,congrArg (fun v => (q:ℚ)*v) B,congrArg (fun v => (w:ℚ)*v) H,
      congrArg (fun v => (w:ℚ)*q*v) c]
  · apply err low high hr
    change 0 ≤ 3*scale r*(((p:ℚ)+w)*(U+V+2*q-24)-q*(U+V))+_+_
    linarith only [a,b,congrArg (fun v => (q:ℚ)*v) A,congrArg (fun v => (q:ℚ)*v) B,
      congrArg (fun v => ((p:ℚ)+w)*v) H,congrArg (fun v => ((p:ℚ)+w)*q*v) c]

end Eight
end E612.Odd.Cross
