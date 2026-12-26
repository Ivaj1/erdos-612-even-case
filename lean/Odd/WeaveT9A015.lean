import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_0 : Slice (root cfg vals data 3) 0 68 :=
  geometry cfg vals data 3 0 68 (by decide +kernel)

theorem g3_68 : Slice (root cfg vals data 3) 68 71 :=
  geometry cfg vals data 3 68 3 (by decide +kernel)

theorem g3_71 : Slice (root cfg vals data 3) 71 72 :=
  geometry cfg vals data 3 71 1 (by decide +kernel)

theorem g3_72 : Slice (root cfg vals data 3) 72 73 :=
  geometry cfg vals data 3 72 1 (by decide +kernel)

theorem g3_73 : Slice (root cfg vals data 3) 73 74 :=
  geometry cfg vals data 3 73 1 (by decide +kernel)

theorem g3_74 : Slice (root cfg vals data 3) 74 75 :=
  geometry cfg vals data 3 74 1 (by decide +kernel)

theorem g3_75 : Slice (root cfg vals data 3) 75 76 :=
  geometry cfg vals data 3 75 1 (by decide +kernel)

theorem g3_76 : Slice (root cfg vals data 3) 76 77 :=
  geometry cfg vals data 3 76 1 (by decide +kernel)

theorem g3_77 : Slice (root cfg vals data 3) 77 78 :=
  geometry cfg vals data 3 77 1 (by decide +kernel)

theorem g3_78 : Slice (root cfg vals data 3) 78 79 :=
  geometry cfg vals data 3 78 1 (by decide +kernel)

theorem g3_79 : Slice (root cfg vals data 3) 79 80 :=
  geometry cfg vals data 3 79 1 (by decide +kernel)

end E612.Odd.Weave.T9
