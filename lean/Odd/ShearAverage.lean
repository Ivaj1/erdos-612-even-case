import Odd.ShearLine
import Odd.HexClaim

namespace E612.Odd.Shear
open Hex
open Grid Mesh Finset
open Joint (Sheet)
set_option maxHeartbeats 3000000

def Funded (ρ : Plan) : Prop :=
  36 ≤ ρ.reach ∧ 0 ≤ ρ.bias ∧ 0 < scale ρ ∧
  ∀ w : Fin 36, 0 < w.val →
    (2*(ρ.radius:ℤ)+1)*fee ρ w.val ≤
      area ρ*(8544*ρ.s.credit w.val)+ρ.bias*((w.val:ℤ)-ρ.s.t)

instance (ρ : Plan) : Decidable (Funded ρ) := by unfold Funded; infer_instance

variable {ρ : Plan} {r c e f u w : ℕ}

theorem cost (T : Sheet ρ.s) (fits : Fitted T) (hp : Safe ρ) (hr : ρ.rank ≤ r) (paid : Funded ρ)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w) :
    ∑ p ∈ domain ρ.radius, raw ρ T r c e f u w p.1 p.2 ≤ ρ.bias*((w:ℤ)-ρ.s.t) := by
  by_cases small : w < 36
  · have all := sum_le_sum (s:=Hex.band ρ.radius) (fun b hb =>
      line T fits hp hr paid.1 hu hw small hw' weight eq hb)
    have h := rows ρ.radius (up ρ w)
      (fun p => raw ρ T r c e f u w p.1 p.2 + 8544*ρ.s.credit w)
    rw [← h,sum_const,nsmul_eq_mul,row_count,sum_add_distrib,sum_const,nsmul_eq_mul,count] at all
    have p := paid.2.2.2 ⟨w,small⟩ hw
    change _ ≤ area ρ*(8544*ρ.s.credit w)+ρ.bias*((w:ℤ)-ρ.s.t) at p
    unfold area at p
    linarith only [all,p]
  have ht := hp.2.1.2.1
  refine le_trans (sum_nonpos ?_) (mul_nonneg paid.2.1 (by omega))
  intro p hp'
  obtain ⟨h,h'⟩ := mem_filter.mp hp'
  obtain ⟨hb,hg⟩ := mem_product.mp h
  exact (point T hp hr hu hw hw' weight eq (mem_Icc.mp h') (mem_Icc.mp hb)
    (mem_Icc.mp hg) (by omega)).2.1 (by omega)

theorem step (T : Sheet ρ.s) (fits : Fitted T) (hp : Safe ρ) (hr : ρ.rank ≤ r) (paid : Funded ρ)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w) :
    pot ρ T r c e u + scale ρ*ρ.s.t ≤ pot ρ T r e f w + scale ρ*w := by
  have h := cost T fits hp hr paid hu hw hw' weight eq
  unfold raw at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,count,sum_sub_distrib,
    cycle ρ.radius (val (ρ:=ρ) T r c e u)] at h
  unfold pot scale area
  linarith only [h]

open Scalar
variable {n : ℕ} {a u : ℕ → ℕ}
theorem no_deficit (T : Sheet ρ.s) (fits : Fitted T) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (paid : Funded ρ) (h : Pairs r ρ.s.t n a u) :
    ρ.s.t*n ≤ ∑ i ∈ range n, u i := by
  let P (i : ℕ) := pot ρ T r (a i) (a (i+1)) (u i)
  have per : Function.Periodic P n := by
    intro i
    unfold P
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i]
  apply sum_caps paid.2.2.1 P per h.pu
  intro i
  exact step T fits hp hr paid (h.full i) (h.full (i+1)) (h.bound i)
    (by exact_mod_cast h.pair i) (h.eq i)

theorem verified (hp : Safe ρ) (paid : Funded ρ) {P : ℕ → ℕ}
    (anc : Adaptive.Anchor P) (old : Joint.Rows ρ.s P 60) (data : Rows ρ.s P 60)
    (hr : ρ.rank ≤ r) : Claim r (ρ.s.t*(3*r-1)) := by
  have hr₂ : 2 ≤ r := (show 2 ≤ ρ.rank from hp.1.2.1).trans hr
  have ht : 0 < ρ.s.t := hp.1.2.2.1
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr₂ ht rfl).mp neg
  exact (not_lt_of_ge (no_deficit (chart old hp.2.1 anc data) (fitted old hp.2.1 anc data) hp hr paid (Hex.relax h)))
    ((Phase.deficit hr₂ rfl h).mp bad)

end E612.Odd.Shear
