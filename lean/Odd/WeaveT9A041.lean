import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g16_12 : Slice (root cfg vals data 16) 12 13 :=
  geometry cfg vals data 16 12 1 (by decide +kernel)

theorem g16_13 : Slice (root cfg vals data 16) 13 16 :=
  geometry cfg vals data 16 13 3 (by decide +kernel)

theorem g16_16 : Slice (root cfg vals data 16) 16 25 :=
  geometry cfg vals data 16 16 9 (by decide +kernel)

theorem g16_25 : Slice (root cfg vals data 16) 25 121 :=
  geometry cfg vals data 16 25 96 (by decide +kernel)

theorem g16_121 : Slice (root cfg vals data 16) 121 130 :=
  geometry cfg vals data 16 121 9 (by decide +kernel)

theorem g17_0 : Slice (root cfg vals data 17) 0 4 :=
  geometry cfg vals data 17 0 4 (by decide +kernel)

theorem g17_4 : Slice (root cfg vals data 17) 4 5 :=
  geometry cfg vals data 17 4 1 (by decide +kernel)

theorem g17_5 : Slice (root cfg vals data 17) 5 6 :=
  geometry cfg vals data 17 5 1 (by decide +kernel)

theorem g17_6 : Slice (root cfg vals data 17) 6 7 :=
  geometry cfg vals data 17 6 1 (by decide +kernel)

theorem g17_7 : Slice (root cfg vals data 17) 7 8 :=
  geometry cfg vals data 17 7 1 (by decide +kernel)

end E612.Odd.Weave.T9
