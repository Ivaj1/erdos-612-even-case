import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_151 : Slice (root cfg vals data 0) 151 152 :=
  geometry cfg vals data 0 151 1 (by decide +kernel)

theorem g0_152 : Slice (root cfg vals data 0) 152 153 :=
  geometry cfg vals data 0 152 1 (by decide +kernel)

theorem g0_153 : Slice (root cfg vals data 0) 153 154 :=
  geometry cfg vals data 0 153 1 (by decide +kernel)

theorem g0_154 : Slice (root cfg vals data 0) 154 155 :=
  geometry cfg vals data 0 154 1 (by decide +kernel)

theorem g0_155 : Slice (root cfg vals data 0) 155 156 :=
  geometry cfg vals data 0 155 1 (by decide +kernel)

theorem g0_156 : Slice (root cfg vals data 0) 156 157 :=
  geometry cfg vals data 0 156 1 (by decide +kernel)

theorem g0_157 : Slice (root cfg vals data 0) 157 158 :=
  geometry cfg vals data 0 157 1 (by decide +kernel)

theorem g0_158 : Slice (root cfg vals data 0) 158 159 :=
  geometry cfg vals data 0 158 1 (by decide +kernel)

theorem g0_159 : Slice (root cfg vals data 0) 159 160 :=
  geometry cfg vals data 0 159 1 (by decide +kernel)

end E612.Odd.Weave.T9
