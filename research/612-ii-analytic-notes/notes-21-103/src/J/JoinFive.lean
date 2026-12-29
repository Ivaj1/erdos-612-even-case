import NinthFit
import ReachFit
namespace E612.Chords
open Large
variable {r t : Int}
theorem fiveHundred (hr : 500≤r) (ht : 1≤t)
    (eight : priceNinth r) (nine : Bows.priceReach r) : (¬Counter r t) ↔ t≤9 :=
  withNinth hr ht eight (Bows.useReach (by omega) nine)
end E612.Chords

#check @E612.Chords.fiveHundred
#print axioms E612.Chords.fiveHundred
