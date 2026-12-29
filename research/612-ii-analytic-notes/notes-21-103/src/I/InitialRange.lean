import FirstFive
import HexFinal
import SevenFinal

namespace E612.Analytic
open HalfCore
variable {r t : Int} {a u : HalfCore.Seq} {n : Nat}

def upper (r : Int) : Int := if r<16 then 5 else if r<1000 then 6 else 7

/-- A sufficient range, with the analytic pieces combined at the common scalar interface. -/
theorem initialRange (hr : 2≤r) (ht : 1≤t) (bound : t≤upper r) (pos : 0<n)
    (pa : per n a) (pu : per n u) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*t*n≤total a 0 n := by
  unfold upper at bound
  by_cases k : t≤5
  · exact throughFive hr ht k pos pa pu ha hu tr cc
  by_cases h : t=6
  · subst t
    exact Hex.six (by split at bound <;> omega) pos pa pu ha hu tr cc
  have i : 1000≤r ∧ t=7 := by split at bound <;> first | omega | split at bound <;> omega
  rw [i.2] at tr ⊢
  exact Seven.seven i.1 pos pa pu ha hu tr cc
end E612.Analytic

#check @E612.Analytic.initialRange
#print axioms E612.Analytic.initialRange
