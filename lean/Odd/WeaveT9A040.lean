import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g15_17 : Slice (root cfg vals data 15) 17 20 :=
  geometry cfg vals data 15 17 3 (by decide +kernel)

theorem g15_20 : Slice (root cfg vals data 15) 20 29 :=
  geometry cfg vals data 15 20 9 (by decide +kernel)

theorem g15_29 : Slice (root cfg vals data 15) 29 32 :=
  geometry cfg vals data 15 29 3 (by decide +kernel)

theorem g15_32 : Slice (root cfg vals data 15) 32 119 :=
  geometry cfg vals data 15 32 87 (by decide +kernel)

theorem g15_119 : Slice (root cfg vals data 15) 119 133 :=
  geometry cfg vals data 15 119 14 (by decide +kernel)

theorem g16_0 : Slice (root cfg vals data 16) 0 7 :=
  geometry cfg vals data 16 0 7 (by decide +kernel)

theorem g16_7 : Slice (root cfg vals data 16) 7 9 :=
  geometry cfg vals data 16 7 2 (by decide +kernel)

theorem g16_9 : Slice (root cfg vals data 16) 9 10 :=
  geometry cfg vals data 16 9 1 (by decide +kernel)

theorem g16_10 : Slice (root cfg vals data 16) 10 11 :=
  geometry cfg vals data 16 10 1 (by decide +kernel)

theorem g16_11 : Slice (root cfg vals data 16) 11 12 :=
  geometry cfg vals data 16 11 1 (by decide +kernel)

end E612.Odd.Weave.T9
