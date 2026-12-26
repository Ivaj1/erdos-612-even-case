import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_88 : Slice (root cfg vals data 3) 88 89 :=
  geometry cfg vals data 3 88 1 (by decide +kernel)

theorem g3_89 : Slice (root cfg vals data 3) 89 90 :=
  geometry cfg vals data 3 89 1 (by decide +kernel)

theorem g3_90 : Slice (root cfg vals data 3) 90 91 :=
  geometry cfg vals data 3 90 1 (by decide +kernel)

theorem g3_91 : Slice (root cfg vals data 3) 91 92 :=
  geometry cfg vals data 3 91 1 (by decide +kernel)

theorem g3_92 : Slice (root cfg vals data 3) 92 93 :=
  geometry cfg vals data 3 92 1 (by decide +kernel)

theorem g3_93 : Slice (root cfg vals data 3) 93 94 :=
  geometry cfg vals data 3 93 1 (by decide +kernel)

theorem g3_94 : Slice (root cfg vals data 3) 94 95 :=
  geometry cfg vals data 3 94 1 (by decide +kernel)

theorem g3_95 : Slice (root cfg vals data 3) 95 96 :=
  geometry cfg vals data 3 95 1 (by decide +kernel)

theorem g3_96 : Slice (root cfg vals data 3) 96 97 :=
  geometry cfg vals data 3 96 1 (by decide +kernel)

end E612.Odd.Weave.T9
