import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_119 : Slice (root cfg vals data 1) 119 120 :=
  geometry cfg vals data 1 119 1 (by decide +kernel)

theorem g1_120 : Slice (root cfg vals data 1) 120 121 :=
  geometry cfg vals data 1 120 1 (by decide +kernel)

theorem g1_121 : Slice (root cfg vals data 1) 121 122 :=
  geometry cfg vals data 1 121 1 (by decide +kernel)

theorem g1_122 : Slice (root cfg vals data 1) 122 123 :=
  geometry cfg vals data 1 122 1 (by decide +kernel)

theorem g1_123 : Slice (root cfg vals data 1) 123 124 :=
  geometry cfg vals data 1 123 1 (by decide +kernel)

theorem g1_124 : Slice (root cfg vals data 1) 124 125 :=
  geometry cfg vals data 1 124 1 (by decide +kernel)

theorem g1_125 : Slice (root cfg vals data 1) 125 126 :=
  geometry cfg vals data 1 125 1 (by decide +kernel)

theorem g1_126 : Slice (root cfg vals data 1) 126 127 :=
  geometry cfg vals data 1 126 1 (by decide +kernel)

end E612.Odd.Weave.T9
