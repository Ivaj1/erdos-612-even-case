import BowSolution
import SecondArmEnd
import Regions
import BroadCycle
namespace E612.Bows
open Large
variable {r t : Int}

theorem allFromTen (hr : 1000≤r) (ht : 10≤t) : Counter r t := by
  by_cases a : t=10
  · subst t;exact Cover.tenth (by omega)
  by_cases b : t=11
  · subst t;exact Lane.SecondArm.eleven hr
  by_cases c : t≤143
  · exact lines hr (by omega) c
  exact Broad.negative (by omega) (by omega)

theorem largeRanks (hr : 1000≤r) (ht : 1≤t) (h8 : t≠8) (h9 : t≠9) :
    (¬Counter r t) ↔ t≤7 := by
  constructor
  · intro h
    by_cases a : t≤7
    · exact a
    exact False.elim (h (allFromTen hr (by omega)))
  intro h
  exact Cover.initial (by omega) ht (by simpa [Analytic.upper,show ¬r<16 by omega,show ¬r<1000 by omega] using h)
end E612.Bows

#check @E612.Bows.allFromTen
#check @E612.Bows.largeRanks
#print axioms E612.Bows.allFromTen
#print axioms E612.Bows.largeRanks
