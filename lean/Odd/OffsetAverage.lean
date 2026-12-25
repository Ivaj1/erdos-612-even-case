import Odd.WindowFixed

/-! A way to use coefficients depending on the transition. We sum over
all offsets at each original edge, so the rounding term cancels on that
edge, before summing around the word. -/
namespace E612.Odd.Offset
open Finset Scalar
variable {r s t x y z u w : ℕ} {K : ℤ}

def push (r s x i : ℕ) := (i+s*x)%r
def width (r s x i : ℕ) := (i+s*x)/r
def err (r s x y z i : ℕ) : ℤ :=
  (i:ℤ) - push r s z (push r s y (push r s x i))

theorem rotate (_hr : 0 < r) (s x : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range r, f (push r s x i) = ∑ i ∈ range r, f i := by
  let g := fun i => f (i%r)
  have a := sum_range_add g (s*x) r
  have b := sum_range_add g r (s*x)
  rw [Nat.add_comm (s*x) r] at a
  have eq : ∑ i ∈ range (s*x), g (r+i) = ∑ i ∈ range (s*x), g i := by
    simp [g,Nat.add_comm r]
  rw [eq] at b
  have h : ∑ i ∈ range r, g (s*x+i) = ∑ i ∈ range r, g i := by
    linarith only [a,b]
  refine Eq.trans ?_ (h.trans ?_) <;> apply sum_congr rfl <;> intro i hi
  · simp only [push,g,Nat.add_comm (s*x) i]
  · exact congrArg f (Nat.mod_eq_of_lt (mem_range.mp hi))

theorem cancel (hr : 0 < r) (s x y z : ℕ) : ∑ i ∈ range r, err r s x y z i = 0 := by
  unfold err
  rw [sum_sub_distrib]
  have h := rotate hr s x (fun i => (push r s z (push r s y i):ℤ))
  have g := rotate hr s y (fun i => (push r s z i:ℤ))
  have f := rotate hr s z (fun i => (i:ℤ))
  exact sub_eq_zero.mpr (h.trans (g.trans f)).symm

theorem motion (hr : 2 ≤ r) (s i : ℕ)
    (eq : x+y+z=t*(3*r-1)+w) :
    err r s x y z i =
      r*((width r s x i:ℤ) + width r s y (push r s x i) +
        width r s z (push r s y (push r s x i)) - 3*(s:ℤ)*t) - s*((w:ℤ)-t) := by
  have e (x i : ℕ) : push r s x i + r*width r s x i = i+s*x :=
    Nat.mod_add_div _ _
  have a := e x i
  have b := e y (push r s x i)
  have c := e z (push r s y (push r s x i))
  zify [show 1 ≤ 3*r by omega] at a b c eq
  unfold err
  linarith only [a,b,c,congrArg ((s:ℤ)*·) eq]

abbrev Labels := ℕ → ℕ → ℕ → ℤ

def pot (P : Labels) (r s x y u i : ℕ) :=
  P (width r s x i) (width r s y (push r s x i)) u

def total (P : Labels) (r s x y u : ℕ) := ∑ i ∈ range r, pot P r s x y u i

def Local (P : Labels) (K : ℤ) (r s t : ℕ) :=
  ∀ x y z u w : ℕ, 0 < x → 0 < y → 0 < z → 0 < u → 0 < w →
    x*w + y*u ≤ 2*r*u*w → x+y+z=t*(3*r-1)+w →
    ∃ L : ℤ, ∀ i < r, pot P r s x y u i + K*t ≤
      pot P r s y z w (push r s x i) + K*w + L*err r s x y z i

theorem step {P : Labels} (hr : 0 < r) (localPay : Local P K r s t)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hw : 0 < w)
    (pair : x*w + y*u ≤ 2*r*u*w) (eq : x+y+z=t*(3*r-1)+w) :
    total P r s x y u + (r*K)*t ≤ total P r s y z w + (r*K)*w := by
  obtain ⟨L, ok⟩ := localPay x y z u w hx hy hz hu hw pair eq
  have h := sum_le_sum (s:=range r) (fun i hi => ok i (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,← mul_sum,cancel hr,
    rotate hr s x (pot P r s y z w),card_range,nsmul_eq_mul,
    nsmul_eq_mul,mul_zero,add_zero] at h
  unfold total
  linarith only [h]

theorem graph {P : Labels} (hr : 2 ≤ r) (ht : 0 < t)
    (hk : 0 < K) (localPay : Local P K r s t) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let F := fun i => total P r s (a i) (a (i+1)) (u i)
  have per : Function.Periodic F n := by
    intro i
    unfold F u
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i]
  apply not_lt_of_ge _ ((Phase.deficit hr rfl h).mp bad)
  apply Hex.sum_caps (K:=r*K) (by positivity) F per h.pu
  intro i
  exact step (by omega) localPay (h.live i) (h.live (i+1)) (h.live (i+2))
    (h.full i) (h.full (i+1)) (h.pair i) (h.eq i)

open Window Window.Fixed in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem separated :
    (∑ i ∈ range 434, if Window.Fixed.w i = 14 then errorAt 18 27 9 b Window.Fixed.w i else 0) = -369 := by
  rw [score_eq]
  decide +kernel

end E612.Odd.Offset
