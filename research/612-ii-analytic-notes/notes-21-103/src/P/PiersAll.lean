import PiersFinal
import DockFinal
import HexFinal
import FirstFive
import RankTwo
namespace E612.Piers
open HalfCore
variable {r t : Int} {a u : HalfCore.Seq} {n : Nat}

/-- At most six for every rank. No upper bound on individual layer widths. -/
theorem throughSix (hr : 2≤r) (ht : 1≤t) (hb : t≤6) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*t*n≤total a 0 n := by
  by_cases b : t≤5
  · exact Analytic.throughFive hr ht b pos pa pu ha hu tr cc
  have : t=6 := by omega
  subst t
  by_cases j : r=2
  · subst r
    exact Double.two (fromChecks hr pos pa pu hu tr cc) ha cc
  by_cases k : r≤5
  · exact six (by omega) pos pa pu ha hu tr cc
  by_cases l : r≤15
  · exact Dock.six (by omega) pos pa pu ha hu tr cc
  exact Hex.six (by omega) pos pa pu ha hu tr cc
end E612.Piers
