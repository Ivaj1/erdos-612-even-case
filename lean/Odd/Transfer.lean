import Odd.StarCharge
import Odd.Excursion

/-! Telescoping on any run of triples. The correction for a long run
depends only on the two widths at each end. -/
namespace E612.Odd.Discharge
open Scalar Finset

def credit (r z : ℕ) := 400*z+3*g r z
def low (r t z : ℕ) := if 5*z+r < 5*r*t then 1 else 0
def count (f : ℕ → ℕ) (a : ℕ → ℕ) (i s : ℕ) :=
  ∑ j ∈ range s, f (a (i+3*j+2))

variable {r t n d s : ℕ} {a u : ℕ → ℕ}

structure Band (r t d : ℕ) : Prop where
  rank : 17 ≤ r
  bot : 5 ≤ t
  top : t ≤ 9
  degree : d=t*(3*r-1)

theorem Band.total (b : Band r t d) : d+t=3*r*t := by
  have := b.rank
  rw [b.degree,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 3*r)]
  ring

theorem Band.high (b : Band r t d) {B : ℕ} (e : d < 2*B) : 5*r*t ≤ 5*B+r := by
  have z := b.total
  have := b.rank
  have := b.top
  rw [mul_assoc] at z ⊢
  omega

variable (b : Band r t d) (h : Word (2*r) d n a u)
include b h

theorem center (i : ℕ) (big : 5*r*t ≤ 5*a (i+2)+r) :
    Star r t (a (i+2)) (u (i+2)) (a (i+1)) (a (i+3)) (u (i+1)) (u (i+3)) := by
  refine ⟨b.rank,b.bot,b.top,h.full _,h.full _,h.full _,h.live _,h.live _,?_,?_,?_,big⟩
  · have e : a (i+1)+a (i+2)+a (i+3)=d+u (i+2) := h.eq (i+1)
    have := b.total
    omega
  · rw [mul_right_comm (2*r)]
    exact h.pair (i+1)
  · rw [add_comm]
    exact h.pair (i+2)

theorem step (i : ℕ) :
    3000*t + credit r (a (i+4)) + credit r (a i) + 24*peak d (a (i+2)) ≤
    1000*(u (i+1)+u (i+2)+u (i+3)) + credit r (a (i+1)) + credit r (a (i+3))
       + 3000*(t-1)*low r t (a (i+2)) := by
  have ex : a (i+4)+u (i+2) = a (i+1)+u (i+3) := h.drift (i+1)
  have ey : a i+u (i+2) = a (i+3)+u (i+1) := (h.drift i).symm
  unfold credit low
  split
  next l =>
    have no : 2*a (i+2) ≤ d := le_of_not_gt (fun w => l.not_ge (b.high w))
    rw [peak,ite_eq_right (not_lt.mpr no),mul_one]
    have := h.full (i+1)
    have := h.full (i+2)
    have := h.full (i+3)
    have := lip r _ _ _ _ (h.full _) (h.full _) ex
    have := lip r _ _ _ _ (h.full _) (h.full _) ey
    omega
  next big =>
    rw [mul_zero]
    have := (center b h i (le_of_not_gt big)).pay b.total ex ey
    omega

theorem segment (i s : ℕ) :
    s*(3000*t) + credit r (a (i+3*s+1)) + credit r (a i) + 24*count (peak d) a i s ≤
    1000*(∑ j ∈ range (3*s), u (i+1+j)) + credit r (a (i+1)) + credit r (a (i+3*s))
       + 3000*(t-1)*count (low r t) a i s := by
  unfold count
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,sum_range_succ (n:=s),Nat.succ_mul,Nat.mul_succ,← add_assoc i,
      sum_range_succ,sum_range_succ,sum_range_succ, mul_add (3000*(t-1))]
    have e := step b h (i+3*s)
    simp only [← add_assoc,show i+1+3*s=i+3*s+1 by omega] at *
    rw [show i+3*s+3+1=i+3*s+4 by omega, show i+3*s+1+1=i+3*s+2 by omega,
      show i+3*s+1+2=i+3*s+3 by omega]
    omega

end E612.Odd.Discharge
