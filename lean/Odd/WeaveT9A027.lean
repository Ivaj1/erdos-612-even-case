import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g6_61 : Slice (root cfg vals data 6) 61 62 :=
  geometry cfg vals data 6 61 1 (by decide +kernel)

theorem g6_62 : Slice (root cfg vals data 6) 62 63 :=
  geometry cfg vals data 6 62 1 (by decide +kernel)

theorem g6_63 : Slice (root cfg vals data 6) 63 64 :=
  geometry cfg vals data 6 63 1 (by decide +kernel)

theorem g6_64 : Slice (root cfg vals data 6) 64 65 :=
  geometry cfg vals data 6 64 1 (by decide +kernel)

theorem g6_65 : Slice (root cfg vals data 6) 65 67 :=
  geometry cfg vals data 6 65 2 (by decide +kernel)

theorem g6_67 : Slice (root cfg vals data 6) 67 70 :=
  geometry cfg vals data 6 67 3 (by decide +kernel)

theorem g6_70 : Slice (root cfg vals data 6) 70 78 :=
  geometry cfg vals data 6 70 8 (by decide +kernel)

theorem g6_78 : Slice (root cfg vals data 6) 78 105 :=
  geometry cfg vals data 6 78 27 (by decide +kernel)

theorem g6_105 : Slice (root cfg vals data 6) 105 147 :=
  geometry cfg vals data 6 105 42 (by decide +kernel)

end E612.Odd.Weave.T9
