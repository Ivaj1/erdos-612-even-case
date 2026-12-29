import PentaFinal
import MiniFinal
import TriFinal
import LowFive
import QuadComplete

namespace E612.Analytic
open HalfCore
variable {r t : Int} {a u : HalfCore.Seq} {n : Nat}

/-- Fifth multiplier, all integral ranks from two. -/
theorem five (hr : 2≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=5*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*5*n≤total a 0 n := by
  rcases (show r=2 ∨ r=3 ∨ (4≤r ∧ r≤8) ∨ 9≤r by omega) with h|h|⟨h,i⟩|h
  · exact SmallFive.lowRank (fromChecks hr pos pa pu hu tr cc) (by omega) ha cc
  · exact TriCase.five (by omega) (by omega) pos pa pu ha hu tr cc
  · exact Mini.five h i pos pa pu ha hu tr cc
  exact Penta.five h pos pa pu ha hu tr cc

/-- First five multipliers, no restriction on the period. -/
theorem throughFive (hr : 2≤r) (ht : 1≤t) (upper : t≤5) (pos : 0<n)
    (pa : per n a) (pu : per n u) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*t*n≤total a 0 n := by
  by_cases b : t≤4
  · exact Quartet.joined hr ht b pos pa pu ha hu tr cc
  rw [show t=5 by omega] at tr ⊢
  exact five hr pos pa pu ha hu tr cc
end E612.Analytic
