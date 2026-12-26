import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g5_74 : Slice (root cfg vals data 5) 74 75 :=
  geometry cfg vals data 5 74 1 (by decide +kernel)

theorem g5_75 : Slice (root cfg vals data 5) 75 78 :=
  geometry cfg vals data 5 75 3 (by decide +kernel)

theorem g5_78 : Slice (root cfg vals data 5) 78 82 :=
  geometry cfg vals data 5 78 4 (by decide +kernel)

theorem g5_82 : Slice (root cfg vals data 5) 82 85 :=
  geometry cfg vals data 5 82 3 (by decide +kernel)

theorem g5_85 : Slice (root cfg vals data 5) 85 94 :=
  geometry cfg vals data 5 85 9 (by decide +kernel)

theorem g5_94 : Slice (root cfg vals data 5) 94 130 :=
  geometry cfg vals data 5 94 36 (by decide +kernel)

theorem g5_130 : Slice (root cfg vals data 5) 130 146 :=
  geometry cfg vals data 5 130 16 (by decide +kernel)

theorem g5_146 : Slice (root cfg vals data 5) 146 160 :=
  geometry cfg vals data 5 146 14 (by decide +kernel)

theorem g5_160 : Slice (root cfg vals data 5) 160 163 :=
  geometry cfg vals data 5 160 3 (by decide +kernel)

theorem g6_0 : Slice (root cfg vals data 6) 0 51 :=
  geometry cfg vals data 6 0 51 (by decide +kernel)

theorem g6_51 : Slice (root cfg vals data 6) 51 52 :=
  geometry cfg vals data 6 51 1 (by decide +kernel)

theorem g6_52 : Slice (root cfg vals data 6) 52 53 :=
  geometry cfg vals data 6 52 1 (by decide +kernel)

end E612.Odd.Weave.T9
