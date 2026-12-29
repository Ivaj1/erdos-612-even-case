import RayUnion
import EightJoin

namespace E612.Rays
open Large
variable {r t : Int}

def priceEight (r : Int) := ∃ f, Eight.limit r f ∧ Eight.splitAll r f

theorem useEight (hr : 3000≤r) (b : priceEight r) : ¬Counter r 8 := by
  obtain ⟨f,l,s⟩:=b
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  have j := Eight.lower l s hr h pa pu (fun i => (ha i).1) hu e cc
  rw [Int.mul_comm r 8] at j
  exact Int.not_lt.mpr j bad

theorem withEight (hr : 100000≤r) (ht : 1≤t)
    (eight : priceEight r) (nine : ¬Counter r 9) : (¬Counter r t) ↔ t≤9 := by
  constructor
  · intro h
    by_cases a : t≤9
    · exact a
    exact False.elim (h (allFromTen (by omega) (by omega)))
  intro h
  by_cases e : t=8
  · subst t;exact useEight (by omega) eight
  by_cases v : t=9
  · subst t;exact nine
  exact (largeRanks (by omega) ht e v).2 (by omega)
end E612.Rays

#check @E612.Rays.withEight
#print E612.Rays.priceEight
#print axioms E612.Rays.useEight
#print axioms E612.Rays.withEight
