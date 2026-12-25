import Odd.Packing

/-! Vary the residue class within a period. A sufficiently wide
singleton can switch phase without consuming the reserve. -/
namespace E612.Odd.Discharge
open Scalar Finset

variable {r t d n i k j b : ℕ} {a u : ℕ → ℕ}

def free (r t B P : ℕ) : Prop := 100*(2*(r*t)+t)+r ≤ 100*(2*B+P)+g r B

/-- Cover centres i+1 through i+k. Parameter b bounds the number
of uncovered centres. No alignment at either endpoint is needed. -/
inductive Tiling (r t : ℕ) (a u : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil (i : ℕ) : Tiling r t a u i 0 0
  | wide {i k b : ℕ} (w : free r t (a (i+1)) (u (i+1)))
      (tail : Tiling r t a u (i+1) k b) : Tiling r t a u i (1+k) b
  | triple {i k b : ℕ} (w : 5*r*t ≤ 5*a (i+2)+r)
      (tail : Tiling r t a u (i+3) k b) : Tiling r t a u i (3+k) b
  | skip {i k b : ℕ} (tail : Tiling r t a u (i+1) k b) : Tiling r t a u i (1+k) (1+b)

def tax (r t : ℕ) := 1250*(r*t)

def Pays (r t : ℕ) (a u : ℕ → ℕ) (i k b : ℕ) :=
  1000*t*k + credit r (a (i+k+1)) + credit r (a i) ≤
    1000*(∑ j ∈ range k, u (i+1+j)) + credit r (a (i+1)) + credit r (a (i+k)) + tax r t*b

theorem Pays.append {l m : ℕ} (h : Pays r t a u i k b) (g : Pays r t a u (i+k) l m) :
    Pays r t a u i (k+l) (b+m) := by
  unfold Pays at *
  rw [sum_range_add,mul_add 1000,mul_add (1000*t),mul_add (tax r t),← add_assoc i k l]
  simp only [← add_assoc,show i+1+k=i+k+1 by omega] at *
  omega

variable (band : Band r t d) (h : Word (2*r) d n a u)
include band h

theorem skip (i : ℕ) : Pays r t a u i 1 1 := by
  have s := h.eq i
  have := h.full (i+1)
  have e := band.total
  rw [mul_assoc] at e
  have j := Nat.mul_le_mul_right t band.rank
  have k := Nat.mul_le_mul_left r band.bot
  rw [mul_comm r 5] at k
  unfold Pays
  rw [sum_range_one,add_zero,mul_one,mul_one]
  unfold credit g tax
  rw [show i+1+1=i+2 by omega]
  omega

theorem wide (i : ℕ) (w : free r t (a (i+1)) (u (i+1))) : Pays r t a u i 1 0 := by
  have s := h.eq i
  have e := band.total
  unfold free g at w
  rw [mul_assoc] at e
  have k := Nat.mul_le_mul_left r band.bot
  rw [mul_comm r 5] at k
  unfold Pays
  rw [sum_range_one,add_zero,mul_one,mul_zero]
  unfold credit g
  rw [show i+1+1=i+2 by omega]
  omega

theorem three_paid (i : ℕ) (w : 5*r*t ≤ 5*a (i+2)+r) : Pays r t a u i 3 0 := by
  have z := step band h i
  rw [low,ite_eq_right (not_lt.mpr w),mul_zero] at z
  unfold Pays
  rw [sum_range_succ,sum_range_succ,sum_range_one,add_zero,mul_zero,
      show i+1+1=i+2 by omega,show i+1+2=i+3 by omega,show i+3+1=i+4 by omega]
  omega

theorem tiles (cover : Tiling r t a u i k b) : Pays r t a u i k b := by
  induction cover with
  | nil i => simp [Pays]
  | wide w _ ih => simpa only [zero_add] using (wide band h _ w).append ih
  | triple w _ ih => simpa only [zero_add] using (three_paid band h _ w).append ih
  | skip _ ih => exact (skip band h _).append ih

theorem bound (cover : Tiling r t a u i n b) :
    12*(r*t*n) ≤ 12*(∑ j ∈ range n, a j) + 5*(r*t)*b := by
  have e := tiles band h cover
  unfold Pays tax at e
  rw [rotate_total u h.pu,show i+n+1=i+1+n by omega,h.pa (i+1),h.pa i] at e
  linarith only [e,h.total,congrArg (· * n) band.total]

theorem holes (bad : failed r t n a) (cover : Tiling r t a u i n b) :
    12 ≤ 5*(r*t)*b := by
  have := bound band h cover
  unfold failed at bad
  omega

end E612.Odd.Discharge
