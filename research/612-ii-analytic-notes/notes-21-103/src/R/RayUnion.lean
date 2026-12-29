import RaySolution
import OddArmEnd
import Regions
namespace E612.Rays
open Large
variable {r t : Int}

theorem allFromTen (hr : 4600≤r) (ht : 10≤t) : Counter r t := by
  by_cases a : t=10
  · subst t;exact Cover.tenth (by omega)
  by_cases b : t=11
  · subst t;exact Lane.OddArm.eleven hr
  by_cases c : t≤215
  · exact lines hr (by omega) c
  exact Pairing.combined (by omega) (by omega)

theorem largeRanks (hr : 4600≤r) (ht : 1≤t) (h8 : t≠8) (h9 : t≠9) :
    (¬Counter r t) ↔ t≤7 := by
  constructor
  · intro h
    by_cases a : t≤7
    · exact a
    exact False.elim (h (allFromTen hr (by omega)))
  intro h
  exact Cover.initial (by omega) ht (by simpa [Analytic.upper,show ¬r<16 by omega,show ¬r<1000 by omega] using h)
end E612.Rays

#check @E612.Rays.allFromTen
#check @E612.Rays.largeRanks
#print axioms E612.Rays.allFromTen
#print axioms E612.Rays.largeRanks
