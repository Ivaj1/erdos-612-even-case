import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_0 : Slice (root cfg vals data 4) 0 64 :=
  geometry cfg vals data 4 0 64 (by decide +kernel)

theorem g4_64 : Slice (root cfg vals data 4) 64 66 :=
  geometry cfg vals data 4 64 2 (by decide +kernel)

theorem g4_66 : Slice (root cfg vals data 4) 66 67 :=
  geometry cfg vals data 4 66 1 (by decide +kernel)

theorem g4_67 : Slice (root cfg vals data 4) 67 68 :=
  geometry cfg vals data 4 67 1 (by decide +kernel)

theorem g4_68 : Slice (root cfg vals data 4) 68 69 :=
  geometry cfg vals data 4 68 1 (by decide +kernel)

theorem g4_69 : Slice (root cfg vals data 4) 69 70 :=
  geometry cfg vals data 4 69 1 (by decide +kernel)

theorem g4_70 : Slice (root cfg vals data 4) 70 71 :=
  geometry cfg vals data 4 70 1 (by decide +kernel)

theorem g4_71 : Slice (root cfg vals data 4) 71 72 :=
  geometry cfg vals data 4 71 1 (by decide +kernel)

theorem g4_72 : Slice (root cfg vals data 4) 72 73 :=
  geometry cfg vals data 4 72 1 (by decide +kernel)

end E612.Odd.Weave.T9
