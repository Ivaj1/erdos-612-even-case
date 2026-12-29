import DeltaThree
import DeltaFour
import DeltaFive
import DeltaSix
import DeltaSeven
import DeltaEight
import DeltaNine
import DeltaTen
import DeltaEleven
import DeltaTwelve
import DeltaThirteen
import DeltaFourteen
import DeltaFifteen
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem global58 (hr : 3≤r) (ht : 58≤t) : Counter r t := by
  by_cases a : 16≤r
  · exact from58 a ht
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact three (by omega)
  · exact islands (fixed4 ht)
  · by_cases b : t=60
    · subst t;exact islands patch5
    exact islands (fixed5 ht b)
  · exact islands (fixed6 ht)
  · by_cases b : t=58
    · subst t;exact islands patch7
    exact islands (fixed7 ht b)
  · exact islands (fixed8 ht)
  · exact islands (fixed9 ht)
  · exact islands (fixed10 ht)
  · exact doubles (twin11 ht)
  · exact doubles (twin12 ht)
  · exact doubles (twin13 ht)
  · exact doubles (twin14 ht)
  · exact doubles (twin15 ht)
end E612.Delta
