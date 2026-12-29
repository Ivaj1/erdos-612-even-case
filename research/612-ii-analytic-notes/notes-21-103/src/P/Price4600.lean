import PriceUnion
namespace E612.Rays
open Large
variable {r t : Int}
theorem at4600 (hr : 4600≤r) (ht : 1≤t)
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

#check @E612.Rays.at4600
#print axioms E612.Rays.at4600
