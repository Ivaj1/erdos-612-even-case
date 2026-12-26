import Odd.PortFrame
import Odd.Tripod

/-! Oriented contributions to the quadratic identity. At a light edge
we send the two ends in opposite directions. We reserve half of a free
neighbouring edge at each end of a run of light edges. -/
namespace E612.Odd.Cross
open Scalar
set_option maxHeartbeats 2400000
variable {r d t x y z p q w : ℕ}

def g (r x p : ℕ) : ℚ := r - (x : ℚ)/p
def half (r d x p y : ℕ) : ℚ :=
  p*(g r x p)^2 + (2*((x:ℚ)+y)-d)*g r x p
def bond (r d x p y q : ℕ) : ℚ := half r d x p y + half r d y q x
def full (r x p : ℕ) : ℚ := 2*((r:ℚ)+1)*(r*(p:ℚ)-x)
def depth (d y w : ℕ) : ℚ := (y:ℚ)-w-(d:ℚ)/2
def allowance (r : ℕ) (l : ℚ) : ℚ := ((r:ℚ)+1)*r/4*max 0 (l-60)

theorem gap_eq (r x : ℕ) (hp : 0<p) : p*g r x p=(r:ℚ)*p-x := by
  have v : (0:ℚ)<p := by exact_mod_cast hp
  unfold g
  field_simp

theorem gaps (hp : 0<p) (hq : 0<q) (e : x*q+y*p≤2*r*p*q) : 0 ≤ g r x p+g r y q := by
  have l : (0:ℚ)<p := by exact_mod_cast hp
  have m : (0:ℚ)<q := by exact_mod_cast hq
  have f : (x:ℚ)*q+y*p≤2*(r:ℚ)*p*q := by exact_mod_cast e
  unfold g;field_simp;linarith

theorem halves (hq : 0<q) (eq : x+y+z=d+q) :
    half r d y q x + half r d y q z = full r y q := by
  have h : (x:ℚ)+y+z=d+q := by exact_mod_cast eq
  have e := gap_eq r y hq
  unfold half full
  linear_combination 2*g r y q * h + (2*g r y q+2*(r+1))*e

theorem positive (hp : 0<p) (hq : 0<q) (e : x*q+y*p≤2*r*p*q)
    (wide : d ≤ 2*(x+y)) : 0 ≤ bond r d x p y q := by
  have w : (d:ℚ) ≤ 2*((x:ℚ)+y) := by exact_mod_cast wide
  unfold bond half
  linarith only [mul_nonneg (sub_nonneg.mpr w) (gaps hp hq e),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p)),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))]

structure End (r t d x y z p q w : ℕ) : Prop where
  rank : 193 ≤ r
  mul : t=8 ∨ t=9
  deg : d=t*(3*r-1)
  prev : 0 < p
  mid : 0 < q
  last : 0 < w
  eq : x+y+z=d+q
  one : x*q+y*p ≤ 2*r*p*q
  two : y*w+z*q ≤ 2*r*q*w
  wide : d+2*w < 2*y
  stop : 2*y ≤ d+2*p

def boundary (r d x y z p q w : ℕ) :=
  bond r d x p y q/2 + half r d y q z + full r z w

namespace End
variable (h : End r t d x y z p q w)
include h

theorem data :
    (193:ℚ) ≤ r ∧ 0 < depth d y w ∧ depth d y w + w ≤ p ∧ (d:ℚ) ≤ 27*r := by
  have a := h.rank
  have b := h.wide
  have c := h.stop
  have f : d ≤ 27*r := by
    have := h.deg;rcases h.mul with e|e <;> rw [e] at this <;> omega
  have bb : (d:ℚ)+2*w < 2*y := by exact_mod_cast b
  have cc : 2*(y:ℚ) ≤ d+2*p := by exact_mod_cast c
  unfold depth
  exact ⟨by exact_mod_cast a,by linarith,by linarith,by exact_mod_cast f⟩

theorem bound :
    p*(g r x p)^2/2 + q*(g r y q)^2 + 2*depth d y w*g r y q +
      2*w*(g r y q+g r z w) ≤ boundary r d x y z p q w := by
  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by
    have := h.wide;exact_mod_cast (show d≤2*(x+y) by omega)
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have ey := mul_nonneg (sub_nonneg.mpr (show g r y q ≤ (r:ℚ) by unfold g; simp;positivity))
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two))
  have g₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
  have g₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
  have e := gap_eq r z h.last
  unfold boundary half bond full depth
  unfold half
  linarith only [ex,ey,g₁,g₂,congrArg (fun v => g r y q*v) e,e,congrArg (fun v => (r:ℚ)*v) e]

theorem coarse :
    ((p:ℚ)+q)*r^2/2-r*((d:ℚ)+q) - 2*r*depth d y w ≤ boundary r d x y z p q w := by
  have w₁ : (d:ℚ) ≤ 2*((x:ℚ)+y) := by
    have := h.wide;exact_mod_cast (show d≤2*(x+y) by omega)
  have ex := mul_nonneg (sub_nonneg.mpr w₁) (gaps h.prev h.mid h.one)
  have v : (0:ℚ)<q := by exact_mod_cast h.mid
  have f : (y:ℚ) ≤ 2*r*q := by
    have w := h.last
    have aux := h.two
    have b : y ≤ 2*r*q := Nat.le_of_mul_le_mul_right (by omega) w
    exact_mod_cast b
  have gy : -(r:ℚ) ≤ g r y q := by unfold g;field_simp;linarith
  have f₁ := mul_nonneg h.data.2.1.le (sub_nonneg.mpr gy)
  have g₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q))
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg (g r x p-r))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg (g r y q-r))
  have eq : (x:ℚ)+y+z=d+q := by exact_mod_cast h.eq
  have h₁ := congrArg (fun v => (r:ℚ)*v) (gap_eq r x h.prev)
  have h₂ := congrArg (fun v => (r:ℚ)*v) (gap_eq r y h.mid)
  have h₃ := congrArg (fun v => (r:ℚ)*v) eq
  have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) z) (Nat.cast_nonneg (α:=ℚ) r)
  have rest : 2*depth d y w*g r y q ≤ half r d y q z + full r z w := by
    have ey := mul_nonneg (sub_nonneg.mpr (show g r y q ≤ (r:ℚ)+1 by
      unfold g;have hn : 0 ≤ (y:ℚ)/q := by positivity
      linarith)) (mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (gaps h.mid h.last h.two))
    have s := mul_nonneg (Nat.cast_nonneg (α:=ℚ) w) (sq_nonneg (g r y q))
    have e := gap_eq r z h.last
    unfold half full depth
    linarith only [g₁,s,ey,e,congrArg (fun v => g r y q*v) e,congrArg (fun v => (r:ℚ)*v) e]
  unfold boundary bond
  have bd : ((p:ℚ)+q)*r^2/2-r*((d:ℚ)+q) ≤ bond r d x p y q/2 := by
    unfold bond half
    linarith only [a,b,h₁,h₂,h₃,h₄,ex]
  unfold bond at bd
  linarith only [bd,rest,f₁]
end End
end E612.Odd.Cross
