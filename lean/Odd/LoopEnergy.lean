import Odd.Orbit

/-! Flux of the three phase coordinates. For a step centred at i the
signed determinant about (rt,rt) is (a i-rt)(u i-t). The following
energy identity needs only the pair inequality and the triple sums. -/
namespace E612.Odd.Flux
open Scalar Finset
variable {r t d n : ℕ} {a u : ℕ → ℕ}

def neg (t : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := t-u i
def pos (t : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := u i-t
def mass (t n : ℕ) (u : ℕ → ℕ) : ℚ := ∑ i ∈ range n, (neg t u i:ℚ)
def shortfall (r t n : ℕ) (a : ℕ → ℕ) : ℚ := r*(t:ℚ)*n-∑ i ∈ range n, (a i:ℚ)
def cross (r t : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  ((a i:ℚ)-r*t)*((u i:ℚ)-t)
def area (r t n : ℕ) (a u : ℕ → ℕ) : ℚ := ∑ i ∈ range n, cross r t a u i
noncomputable def q (a u : ℕ → ℕ) (i : ℕ) : ℚ := (a i:ℚ)/u i
noncomputable def drift (t : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  q a u i*((u i:ℚ)-t)^2

theorem sd (bad : failed r t n a) : 0 < shortfall r t n a := by
  unfold shortfall
  exact sub_pos.mpr (by unfold failed at bad;exact_mod_cast bad)

theorem vel (t : ℕ) (u : ℕ → ℕ) (i) :
    (u i:ℚ)-t = (pos t u i:ℚ)-neg t u i := by
  have e : u i + neg t u i = pos t u i + t := by unfold pos neg;omega
  linarith only [show (u i:ℚ)+neg t u i = pos t u i + (t:ℚ) by exact_mod_cast e]

theorem joint_gap (h : Word (2*r) d n a u) :
    0 ≤ ∑ i ∈ range n, gap r a u i := by
  have rep : Function.Periodic (gap r a u) n :=
    fun i => by unfold gap;rw [h.pa i,h.pu i]
  have e := sum_nonneg (s:=range n) fun i _ => h.joint i
  rw [sum_add_distrib,Circuit.shift rep] at e
  linarith

theorem product (h : Word (2*r) d n a u) (i) :
    q a u i*(u i:ℚ) = a i :=
  div_mul_cancel₀ _ (by exact_mod_cast (h.full i).ne')

theorem balance (hr : 2 ≤ r) (hd : d=t*(3*r-1)) :
    (d:ℚ)+t = 3*(r:ℚ)*t := by
  rw [hd]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 3*r)]
  ring

theorem energy (h : Word (2*r) d n a u) (hr : 2 ≤ r) (hd : d=t*(3*r-1)) :
    area r t n a u = (∑ i ∈ range n, drift t a u i) +
      (t:ℚ)^2 * (∑ i ∈ range n, gap r a u i) + d*shortfall r t n a := by
  have tot : 3*(∑ i ∈ range n, (a i:ℚ)) = d*(n:ℚ)+∑ i ∈ range n, (u i:ℚ) := by
    exact_mod_cast h.total
  have step (i : ℕ) : cross r t a u i = drift t a u i + (t:ℚ)^2*gap r a u i +
      (t:ℚ)*a i-r*(t:ℚ)*u i := by
    change _ = drift t a u i + (t:ℚ)^2*((r:ℚ)-q a u i) + _ - _
    unfold cross drift
    linarith only [congrArg (fun v : ℚ => v*((u i:ℚ)-2*t)) (product h i)]
  have e := sum_congr (s₁:=range n) rfl fun i _ => step i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at e
  unfold area shortfall
  rw [e]
  linarith only [congrArg (fun v : ℚ => v*r*t) tot,
    congrArg (fun v : ℚ => v * (∑ i ∈ range n, (a i:ℚ))) (balance hr hd)]

theorem momentum (h : Word (2*r) d n a u) (t : ℕ) :
    (∑ i ∈ range n, q a u i*pos t u i) - (∑ i ∈ range n, q a u i*neg t u i) =
      (t:ℚ)*(∑ i ∈ range n, gap r a u i)-shortfall r t n a := by
  have step (i : ℕ) : q a u i*pos t u i - q a u i*neg t u i =
      (t:ℚ)*gap r a u i + (a i:ℚ) - r*t := by
    change _ = (t:ℚ)*((r:ℚ)-q a u i)+_ - _
    rw [← mul_sub,← vel]
    linarith only [product h i]
  have e := sum_congr (s₁:=range n) rfl fun i _ => step i
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at e
  unfold shortfall
  linarith only [e]

end E612.Odd.Flux
