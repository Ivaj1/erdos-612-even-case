import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g18_19 : Slice (root cfg vals data 18) 19 124 :=
  geometry cfg vals data 18 19 105 (by decide +kernel)

theorem g19_0 : Slice (root cfg vals data 19) 0 3 :=
  geometry cfg vals data 19 0 3 (by decide +kernel)

theorem g19_3 : Slice (root cfg vals data 19) 3 13 :=
  geometry cfg vals data 19 3 10 (by decide +kernel)

theorem g19_13 : Slice (root cfg vals data 19) 13 121 :=
  geometry cfg vals data 19 13 108 (by decide +kernel)

theorem g20_0 : Slice (root cfg vals data 20) 0 11 :=
  geometry cfg vals data 20 0 11 (by decide +kernel)

theorem g20_11 : Slice (root cfg vals data 20) 11 118 :=
  geometry cfg vals data 20 11 107 (by decide +kernel)

theorem g21_0 : Slice (root cfg vals data 21) 0 33 :=
  geometry cfg vals data 21 0 33 (by decide +kernel)

theorem g21_33 : Slice (root cfg vals data 21) 33 115 :=
  geometry cfg vals data 21 33 82 (by decide +kernel)

theorem g22_0 : Slice (root cfg vals data 22) 0 99 :=
  geometry cfg vals data 22 0 99 (by decide +kernel)

theorem g22_99 : Slice (root cfg vals data 22) 99 112 :=
  geometry cfg vals data 22 99 13 (by decide +kernel)

theorem g23_0 : Slice (root cfg vals data 23) 0 109 :=
  geometry cfg vals data 23 0 109 (by decide +kernel)

end E612.Odd.Weave.T9
