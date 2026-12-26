import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_160 : Slice (root cfg vals data 0) 160 161 :=
  geometry cfg vals data 0 160 1 (by decide +kernel)

theorem g0_161 : Slice (root cfg vals data 0) 161 162 :=
  geometry cfg vals data 0 161 1 (by decide +kernel)

theorem g0_162 : Slice (root cfg vals data 0) 162 163 :=
  geometry cfg vals data 0 162 1 (by decide +kernel)

theorem g0_163 : Slice (root cfg vals data 0) 163 164 :=
  geometry cfg vals data 0 163 1 (by decide +kernel)

theorem g0_164 : Slice (root cfg vals data 0) 164 165 :=
  geometry cfg vals data 0 164 1 (by decide +kernel)

theorem g0_165 : Slice (root cfg vals data 0) 165 166 :=
  geometry cfg vals data 0 165 1 (by decide +kernel)

theorem g0_166 : Slice (root cfg vals data 0) 166 167 :=
  geometry cfg vals data 0 166 1 (by decide +kernel)

theorem g0_167 : Slice (root cfg vals data 0) 167 168 :=
  geometry cfg vals data 0 167 1 (by decide +kernel)

end E612.Odd.Weave.T9
