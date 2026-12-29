import BowUnion
import OctetJoin

namespace E612.Bows
open Large
variable {r t : Int}

def priceOctet (r : Int) := ∃ f, Octet.limit r f ∧ Octet.splitAll r f

theorem useOctet (hr : 1000≤r) (b : priceOctet r) : ¬Counter r 8 := by
  obtain ⟨f,l,s⟩:=b
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  have j := Octet.lower l s hr h pa pu (fun i => (ha i).1) hu e cc
  rw [Int.mul_comm r 8] at j
  exact Int.not_lt.mpr j bad

theorem withOctet (hr : 1000≤r) (ht : 1≤t)
    (eight : priceOctet r) (nine : ¬Counter r 9) : (¬Counter r t) ↔ t≤9 := by
  constructor
  · intro h
    by_cases a : t≤9
    · exact a
    exact False.elim (h (allFromTen (by omega) (by omega)))
  intro h
  by_cases e : t=8
  · subst t;exact useOctet (by omega) eight
  by_cases v : t=9
  · subst t;exact nine
  exact (largeRanks (by omega) ht e v).2 (by omega)
end E612.Bows

#check @E612.Bows.withOctet
#print E612.Bows.priceOctet
#print axioms E612.Bows.useOctet
#print axioms E612.Bows.withOctet
