import Odd.RimLine

/-! Only positive layer widths are needed in the graph reduction. -/
namespace E612.Odd.Rim
open Hex (Plan Pairs area domain scale rows cycle count row_count up)
open Vary (Tariff Fund Paid)
def pot (p : Pad) (ρ : Plan) (T : Joint.Sheet ρ.s) (r c e u : ℕ) :=
  ∑ x ∈ domain ρ.radius, val (ρ:=ρ) p T r c e u x.1 x.2

open Grid Mesh Finset
open Joint (Sheet)
set_option maxHeartbeats 3000000

open Reserve (Extra)
variable {E : Extra}
variable {pad : Pad} {M : Tariff} {ρ : Plan} {r c e f u w : ℕ}

theorem cost (T : Sheet ρ.s) (fits : Fund ρ M T E)
    (pd : FitsPad ρ M pad) (bd : Border T pad) (hp : Safe ρ) (hr : ρ.rank ≤ r) (paid : Paid ρ M)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w) :
    ∑ p ∈ domain ρ.radius, raw pad ρ T r c e f u w p.1 p.2 ≤ ρ.bias*((w:ℤ)-ρ.s.t) := by
  by_cases small : w < 36
  · have all := sum_le_sum (s:=Hex.band ρ.radius) (fun b hb =>
      line T fits pd bd hc he hf hp hr paid.1 hu hw small hw' weight eq hb)
    have h := rows ρ.radius (up ρ w)
      (fun p => raw pad ρ T r c e f u w p.1 p.2 + 8544*M.credit w)
    rw [← h,sum_const,nsmul_eq_mul,row_count,sum_add_distrib,sum_const,nsmul_eq_mul,count] at all
    have p := paid.2.2.2 ⟨w,small⟩ hw
    change _ ≤ area ρ*(8544*M.credit w)+ρ.bias*((w:ℤ)-ρ.s.t) at p
    unfold area at p
    linarith only [all,p]
  have ht := hp.2.1.2.1
  refine le_trans (sum_nonpos ?_) (mul_nonneg paid.2.1 (by omega))
  intro p _
  exact (point (b:=p.1) (g:=p.2) (a:=-p.1-p.2) (u:=u) pd.1 T hp hr eq (by omega)).2 (by omega)

theorem step (T : Sheet ρ.s) (fits : Fund ρ M T E)
    (pd : FitsPad ρ M pad) (bd : Border T pad) (hp : Safe ρ) (hr : ρ.rank ≤ r) (paid : Paid ρ M)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w) :
    pot pad ρ T r c e u + scale ρ*ρ.s.t ≤ pot pad ρ T r e f w + scale ρ*w := by
  have h := cost T fits pd bd hp hr paid hc he hf hu hw hw' weight eq
  unfold raw at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,count,sum_sub_distrib,
    cycle ρ.radius (val (ρ:=ρ) pad T r c e u)] at h
  unfold pot scale area
  linarith only [h]

open Scalar
variable {n : ℕ} {a u : ℕ → ℕ}
theorem no_deficit (T : Sheet ρ.s) (fits : Fund ρ M T E)
    (pd : FitsPad ρ M pad) (bd : Border T pad) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (paid : Paid ρ M) (live : ∀ i, 0 < a i) (h : Pairs r ρ.s.t n a u) :
    ρ.s.t*n ≤ ∑ i ∈ range n, u i := by
  let P (i : ℕ) := pot pad ρ T r (a i) (a (i+1)) (u i)
  have per : Function.Periodic P n := by
    intro i
    unfold P
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i]
  apply Hex.sum_caps paid.2.2.1 P per h.pu
  intro i
  exact step T fits pd bd hp hr paid (live i) (live (i+1)) (live (i+2))
    (h.full i) (h.full (i+1)) (h.bound i)
    (by exact_mod_cast h.pair i) (h.eq i)

theorem verified (hp : Safe ρ) (paid : Paid ρ M) (T : Sheet ρ.s) (fits : Fund ρ M T E)
    (pd : FitsPad ρ M pad) (bd : Border T pad) (hr : ρ.rank ≤ r) : Claim r (ρ.s.t*(3*r-1)) := by
  have hr₂ : 2 ≤ r := (show 2 ≤ ρ.rank from hp.1.2.1).trans hr
  have ht : 0 < ρ.s.t := hp.1.2.2.1
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr₂ ht rfl).mp neg
  exact (not_lt_of_ge (no_deficit T fits pd bd hp hr paid h.live (Hex.relax h)))
    ((Phase.deficit hr₂ rfl h).mp bad)

end E612.Odd.Rim
