import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g17_8 : Slice (root cfg vals data 17) 8 9 :=
  geometry cfg vals data 17 8 1 (by decide +kernel)

theorem g17_9 : Slice (root cfg vals data 17) 9 12 :=
  geometry cfg vals data 17 9 3 (by decide +kernel)

theorem g17_12 : Slice (root cfg vals data 17) 12 21 :=
  geometry cfg vals data 17 12 9 (by decide +kernel)

theorem g17_21 : Slice (root cfg vals data 17) 21 126 :=
  geometry cfg vals data 17 21 105 (by decide +kernel)

theorem g17_126 : Slice (root cfg vals data 17) 126 127 :=
  geometry cfg vals data 17 126 1 (by decide +kernel)

theorem g18_0 : Slice (root cfg vals data 18) 0 1 :=
  geometry cfg vals data 18 0 1 (by decide +kernel)

theorem g18_1 : Slice (root cfg vals data 18) 1 2 :=
  geometry cfg vals data 18 1 1 (by decide +kernel)

theorem g18_2 : Slice (root cfg vals data 18) 2 3 :=
  geometry cfg vals data 18 2 1 (by decide +kernel)

theorem g18_3 : Slice (root cfg vals data 18) 3 4 :=
  geometry cfg vals data 18 3 1 (by decide +kernel)

theorem g18_4 : Slice (root cfg vals data 18) 4 5 :=
  geometry cfg vals data 18 4 1 (by decide +kernel)

theorem g18_5 : Slice (root cfg vals data 18) 5 8 :=
  geometry cfg vals data 18 5 3 (by decide +kernel)

theorem g18_8 : Slice (root cfg vals data 18) 8 19 :=
  geometry cfg vals data 18 8 11 (by decide +kernel)

end E612.Odd.Weave.T9
