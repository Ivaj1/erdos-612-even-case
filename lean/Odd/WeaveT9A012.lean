import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g2_108 : Slice (root cfg vals data 2) 108 109 :=
  geometry cfg vals data 2 108 1 (by decide +kernel)

theorem g2_109 : Slice (root cfg vals data 2) 109 110 :=
  geometry cfg vals data 2 109 1 (by decide +kernel)

theorem g2_110 : Slice (root cfg vals data 2) 110 111 :=
  geometry cfg vals data 2 110 1 (by decide +kernel)

theorem g2_111 : Slice (root cfg vals data 2) 111 112 :=
  geometry cfg vals data 2 111 1 (by decide +kernel)

theorem g2_112 : Slice (root cfg vals data 2) 112 113 :=
  geometry cfg vals data 2 112 1 (by decide +kernel)

theorem g2_113 : Slice (root cfg vals data 2) 113 114 :=
  geometry cfg vals data 2 113 1 (by decide +kernel)

theorem g2_114 : Slice (root cfg vals data 2) 114 115 :=
  geometry cfg vals data 2 114 1 (by decide +kernel)

theorem g2_115 : Slice (root cfg vals data 2) 115 116 :=
  geometry cfg vals data 2 115 1 (by decide +kernel)

end E612.Odd.Weave.T9
