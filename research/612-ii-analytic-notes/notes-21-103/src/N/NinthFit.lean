import Assemble500
import NinthJoin

namespace E612.Chords
open Large
variable {r t : Int}

def priceNinth (r : Int) := ∃ f, Ninth.limit r f ∧ Ninth.splitAll r f

theorem useNinth (hr : 400≤r) (b : priceNinth r) : ¬Counter r 8 := by
  obtain ⟨f,l,s⟩:=b
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  have j := Ninth.lower l s hr h pa pu (fun i => (ha i).1) hu e cc
  rw [Int.mul_comm 8 r] at bad
  exact Int.not_lt.mpr j bad

theorem withNinth (hr : 500≤r) (ht : 1≤t)
    (eight : priceNinth r) (nine : ¬Counter r 9) : (¬Counter r t) ↔ t≤9 := by
  constructor
  · intro h
    by_cases a : t≤9
    · exact a
    exact False.elim (h (allFromTen (by omega) (by omega)))
  intro h
  by_cases e : t=8
  · subst t;exact useNinth (by omega) eight
  by_cases v : t=9
  · subst t;exact nine
  exact (largeRanks (by omega) ht e v).2 (by omega)
end E612.Chords

#check @E612.Chords.withNinth
#print E612.Chords.priceNinth
#print axioms E612.Chords.useNinth
#print axioms E612.Chords.withNinth
