import ChordSolution
import CascadeEnd
import Regions
import BendFinal
namespace E612.Chords
open Large
variable {r t : Int}

theorem allFromTen (hr : 500≤r) (ht : 10≤t) : Counter r t := by
  by_cases a : t=10
  · subst t;exact Cover.tenth (by omega)
  by_cases b : t=11
  · subst t;exact Lane.Cascade.eleven hr
  exact lines hr (by omega)

theorem useSeven (hr : 250≤r) : ¬Counter r 7 := by
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  rw [Int.mul_comm 7 r] at bad
  exact Int.not_lt.mpr (Bend.seven hr h pa pu (fun i => (ha i).1) hu e cc) bad

theorem largeRanks (hr : 500≤r) (ht : 1≤t) (h8 : t≠8) (h9 : t≠9) :
    (¬Counter r t) ↔ t≤7 := by
  constructor
  · intro h
    by_cases a : t≤7
    · exact a
    exact False.elim (h (allFromTen hr (by omega)))
  intro h
  by_cases f : t=7
  · subst t;exact useSeven (by omega)
  apply Cover.initial (by omega) ht
  unfold Analytic.upper
  split <;> try split <;> omega
  all_goals omega
end E612.Chords

#check @E612.Chords.allFromTen
#check @E612.Chords.largeRanks
#print axioms E612.Chords.useSeven
#print axioms E612.Chords.allFromTen
#print axioms E612.Chords.largeRanks
