import Odd.HexAverage
import Odd.JointBridge
import Odd.Projection
import Odd.ShortCircuit

/-! Only the pair relaxation is needed by the hexagon proof. The bridge
from graphs uses the necessary direction of the exact word criterion. -/
namespace E612.Odd.Hex
open Finset Scalar
open Joint (Sheet)
variable {ρ : Plan} {r n t : ℕ} {a u : ℕ → ℕ}

structure Pairs (r t n : ℕ) (a u : ℕ → ℕ) : Prop where
  pa : Function.Periodic a n
  pu : Function.Periodic u n
  full : ∀ i, 1 ≤ u i
  eq : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1)
  pair : ∀ i, a i*u (i+1)+a (i+1)*u i ≤ 2*r*u i*u (i+1)

theorem relax (h : Word (2*r) (t*(3*r-1)) n a u) : Pairs r t n a u :=
  ⟨h.pa,h.pu,h.full,h.eq,h.pair⟩

theorem Pairs.bound (h : Pairs r t n a u) (i : ℕ) :
    a (i+1) ≤ 2*r*u (i+1) := by
  have e := h.pair i
  rw [mul_right_comm (2*r)] at e
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_left _ _) e) (h.full i)

theorem sum_caps {K : ℤ} (hK : 0 < K) (P : ℕ → ℤ) (hp : Function.Periodic P n)
    (hu : Function.Periodic u n)
    (step : ∀ i, P i + K*t ≤ P (i+1)+K*u (i+1)) :
    t*n ≤ ∑ i ∈ range n, u i := by
  have h := sum_le_sum (s:=range n) (fun i _ => step i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,Circuit.shift hp,← Nat.cast_sum,Circuit.shift hu] at h
  have hh : K*((t:ℤ)*n) ≤ K*↑(∑ i ∈ range n, u i) := by linarith only [h]
  exact_mod_cast le_of_mul_le_mul_left hh hK

theorem no_deficit (T : Sheet ρ.s) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (paid : Funded ρ) (h : Pairs r ρ.s.t n a u) :
    ρ.s.t*n ≤ ∑ i ∈ range n, u i := by
  let P (i : ℕ) := pot ρ T r (a i) (a (i+1)) (u i)
  have per : Function.Periodic P n := by
    intro i
    unfold P
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i]
  apply sum_caps paid.2.2.1 P per h.pu
  intro i
  exact step T hp hr paid (h.full i) (h.full (i+1)) (h.bound i)
    (by exact_mod_cast h.pair i) (h.eq i)

theorem verified (hp : Safe ρ) (paid : Funded ρ) {P : ℕ → ℕ}
    (anc : Adaptive.Anchor P) (data : Joint.Rows ρ.s P 60)
    (hr : ρ.rank ≤ r) : Claim r (ρ.s.t*(3*r-1)) := by
  have hr₂ : 2 ≤ r := (show 2 ≤ ρ.rank from hp.1.2.1).trans hr
  have ht : 0 < ρ.s.t := hp.1.2.2.1
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr₂ ht rfl).mp neg
  exact (not_lt_of_ge (no_deficit (Joint.chart hp.2.1 anc data) hp hr paid (relax h)))
    ((Phase.deficit hr₂ rfl h).mp bad)

end E612.Odd.Hex
