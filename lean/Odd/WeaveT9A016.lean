import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_80 : Slice (root cfg vals data 3) 80 81 :=
  geometry cfg vals data 3 80 1 (by decide +kernel)

theorem g3_81 : Slice (root cfg vals data 3) 81 82 :=
  geometry cfg vals data 3 81 1 (by decide +kernel)

theorem g3_82 : Slice (root cfg vals data 3) 82 83 :=
  geometry cfg vals data 3 82 1 (by decide +kernel)

theorem g3_83 : Slice (root cfg vals data 3) 83 84 :=
  geometry cfg vals data 3 83 1 (by decide +kernel)

theorem g3_84 : Slice (root cfg vals data 3) 84 85 :=
  geometry cfg vals data 3 84 1 (by decide +kernel)

theorem g3_85 : Slice (root cfg vals data 3) 85 86 :=
  geometry cfg vals data 3 85 1 (by decide +kernel)

theorem g3_86 : Slice (root cfg vals data 3) 86 87 :=
  geometry cfg vals data 3 86 1 (by decide +kernel)

theorem g3_87 : Slice (root cfg vals data 3) 87 88 :=
  geometry cfg vals data 3 87 1 (by decide +kernel)

end E612.Odd.Weave.T9
