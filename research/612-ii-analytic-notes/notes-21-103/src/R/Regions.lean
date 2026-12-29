import RankTwo
import Covered

namespace E612.Cover
open Large HalfCore
set_option maxHeartbeats 2800000
variable {r t : Int}

theorem second (t : Int) : ¬Counter 2 t := by
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  have d := fromChecks (show (2:Int)≤2 by decide) h pa pu hu e cc
  have k := Double.two d (fun i => (ha i).1) cc
  rw [Int.mul_comm t 2] at bad
  exact Int.not_lt.mpr k bad

theorem tail (hr : 2≤r) (ht : 216≤t) : (¬Counter r t) ↔ r=2 := by
  constructor
  · intro h
    by_cases e : r=2
    · exact e
    exact False.elim (h (Pairing.combined (by omega) ht))
  rintro rfl
  exact second t

def known (r t : Int) : Prop :=
  r=2 ∨ t≤Analytic.upper r ∨ down r t

theorem classified (hr : 2≤r) (ht : 1≤t) (range : known r t) :
    (¬Counter r t) ↔ (r=2 ∨ t≤Analytic.upper r) := by
  by_cases h : r=2
  · subst r
    exact iff_of_true (second t) (.inl rfl)
  rw [or_iff_right h]
  exact onRegion hr ht (Or.resolve_left range h)

end E612.Cover

#check @E612.Cover.tail
#check @E612.Cover.classified
#print axioms E612.Double.side
#print axioms E612.Double.noCharge
#print axioms E612.Double.two
#print axioms E612.Cover.second
#print axioms E612.Cover.tail
#print axioms E612.Cover.classified
