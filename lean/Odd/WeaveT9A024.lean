import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g5_65 : Slice (root cfg vals data 5) 65 66 :=
  geometry cfg vals data 5 65 1 (by decide +kernel)

theorem g5_66 : Slice (root cfg vals data 5) 66 67 :=
  geometry cfg vals data 5 66 1 (by decide +kernel)

theorem g5_67 : Slice (root cfg vals data 5) 67 68 :=
  geometry cfg vals data 5 67 1 (by decide +kernel)

theorem g5_68 : Slice (root cfg vals data 5) 68 69 :=
  geometry cfg vals data 5 68 1 (by decide +kernel)

theorem g5_69 : Slice (root cfg vals data 5) 69 70 :=
  geometry cfg vals data 5 69 1 (by decide +kernel)

theorem g5_70 : Slice (root cfg vals data 5) 70 71 :=
  geometry cfg vals data 5 70 1 (by decide +kernel)

theorem g5_71 : Slice (root cfg vals data 5) 71 72 :=
  geometry cfg vals data 5 71 1 (by decide +kernel)

theorem g5_72 : Slice (root cfg vals data 5) 72 73 :=
  geometry cfg vals data 5 72 1 (by decide +kernel)

theorem g5_73 : Slice (root cfg vals data 5) 73 74 :=
  geometry cfg vals data 5 73 1 (by decide +kernel)

end E612.Odd.Weave.T9
