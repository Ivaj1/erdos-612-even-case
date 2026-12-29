import OctetFit
import ReachFit
namespace E612.Bows
open Large
variable {r t : Int}
theorem thousand (hr : 1000≤r) (ht : 1≤t)
    (eight : priceOctet r) (nine : priceReach r) : (¬Counter r t) ↔ t≤9 :=
  withOctet hr ht eight (useReach (by omega) nine)
end E612.Bows

#check @E612.Bows.thousand
#print axioms E612.Bows.thousand
