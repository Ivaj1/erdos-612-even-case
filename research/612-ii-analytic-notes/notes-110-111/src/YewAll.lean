import YewFlat
import YewThree
import YewFour
import YewFive

namespace E612.Yew
open E612.Large
theorem negative {t : Int} (ht : 32≤t) : Counter 4 t := by
  rcases (show 11*t%7≤2 ∨ 11*t%7=3 ∨ 11*t%7=4 ∨ 5≤11*t%7 by omega)
    with m|m|m|m
  · exact chosen (flat ht m)
  · exact chosen (rise ht m)
  · exact chosen (bump ht m)
  exact chosen (dip ht m)
end E612.Yew
