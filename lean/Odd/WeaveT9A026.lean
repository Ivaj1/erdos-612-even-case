import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g6_53 : Slice (root cfg vals data 6) 53 54 :=
  geometry cfg vals data 6 53 1 (by decide +kernel)

theorem g6_54 : Slice (root cfg vals data 6) 54 55 :=
  geometry cfg vals data 6 54 1 (by decide +kernel)

theorem g6_55 : Slice (root cfg vals data 6) 55 56 :=
  geometry cfg vals data 6 55 1 (by decide +kernel)

theorem g6_56 : Slice (root cfg vals data 6) 56 57 :=
  geometry cfg vals data 6 56 1 (by decide +kernel)

theorem g6_57 : Slice (root cfg vals data 6) 57 58 :=
  geometry cfg vals data 6 57 1 (by decide +kernel)

theorem g6_58 : Slice (root cfg vals data 6) 58 59 :=
  geometry cfg vals data 6 58 1 (by decide +kernel)

theorem g6_59 : Slice (root cfg vals data 6) 59 60 :=
  geometry cfg vals data 6 59 1 (by decide +kernel)

theorem g6_60 : Slice (root cfg vals data 6) 60 61 :=
  geometry cfg vals data 6 60 1 (by decide +kernel)

end E612.Odd.Weave.T9
