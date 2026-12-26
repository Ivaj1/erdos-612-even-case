import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_140 : Slice (root cfg vals data 4) 140 154 :=
  geometry cfg vals data 4 140 14 (by decide +kernel)

theorem g4_154 : Slice (root cfg vals data 4) 154 166 :=
  geometry cfg vals data 4 154 12 (by decide +kernel)

theorem g5_0 : Slice (root cfg vals data 5) 0 58 :=
  geometry cfg vals data 5 0 58 (by decide +kernel)

theorem g5_58 : Slice (root cfg vals data 5) 58 59 :=
  geometry cfg vals data 5 58 1 (by decide +kernel)

theorem g5_59 : Slice (root cfg vals data 5) 59 60 :=
  geometry cfg vals data 5 59 1 (by decide +kernel)

theorem g5_60 : Slice (root cfg vals data 5) 60 61 :=
  geometry cfg vals data 5 60 1 (by decide +kernel)

theorem g5_61 : Slice (root cfg vals data 5) 61 62 :=
  geometry cfg vals data 5 61 1 (by decide +kernel)

theorem g5_62 : Slice (root cfg vals data 5) 62 63 :=
  geometry cfg vals data 5 62 1 (by decide +kernel)

theorem g5_63 : Slice (root cfg vals data 5) 63 64 :=
  geometry cfg vals data 5 63 1 (by decide +kernel)

theorem g5_64 : Slice (root cfg vals data 5) 64 65 :=
  geometry cfg vals data 5 64 1 (by decide +kernel)

end E612.Odd.Weave.T9
