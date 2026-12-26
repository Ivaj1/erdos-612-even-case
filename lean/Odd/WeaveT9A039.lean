import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g14_22 : Slice (root cfg vals data 14) 22 25 :=
  geometry cfg vals data 14 22 3 (by decide +kernel)

theorem g14_25 : Slice (root cfg vals data 14) 25 34 :=
  geometry cfg vals data 14 25 9 (by decide +kernel)

theorem g14_34 : Slice (root cfg vals data 14) 34 52 :=
  geometry cfg vals data 14 34 18 (by decide +kernel)

theorem g14_52 : Slice (root cfg vals data 14) 52 136 :=
  geometry cfg vals data 14 52 84 (by decide +kernel)

theorem g15_0 : Slice (root cfg vals data 15) 0 12 :=
  geometry cfg vals data 15 0 12 (by decide +kernel)

theorem g15_12 : Slice (root cfg vals data 15) 12 13 :=
  geometry cfg vals data 15 12 1 (by decide +kernel)

theorem g15_13 : Slice (root cfg vals data 15) 13 14 :=
  geometry cfg vals data 15 13 1 (by decide +kernel)

theorem g15_14 : Slice (root cfg vals data 15) 14 15 :=
  geometry cfg vals data 15 14 1 (by decide +kernel)

theorem g15_15 : Slice (root cfg vals data 15) 15 16 :=
  geometry cfg vals data 15 15 1 (by decide +kernel)

theorem g15_16 : Slice (root cfg vals data 15) 16 17 :=
  geometry cfg vals data 15 16 1 (by decide +kernel)

end E612.Odd.Weave.T9
