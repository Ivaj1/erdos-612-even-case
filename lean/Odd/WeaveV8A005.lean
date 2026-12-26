import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_160 : Slice (root cfg vals data 0) 160 162 :=
  geometry cfg vals data 0 160 2 (by decide +kernel)

theorem g0_162 : Slice (root cfg vals data 0) 162 164 :=
  geometry cfg vals data 0 162 2 (by decide +kernel)

theorem g0_164 : Slice (root cfg vals data 0) 164 166 :=
  geometry cfg vals data 0 164 2 (by decide +kernel)

theorem g0_166 : Slice (root cfg vals data 0) 166 168 :=
  geometry cfg vals data 0 166 2 (by decide +kernel)

theorem g0_168 : Slice (root cfg vals data 0) 168 170 :=
  geometry cfg vals data 0 168 2 (by decide +kernel)

theorem g0_170 : Slice (root cfg vals data 0) 170 172 :=
  geometry cfg vals data 0 170 2 (by decide +kernel)

theorem g0_172 : Slice (root cfg vals data 0) 172 174 :=
  geometry cfg vals data 0 172 2 (by decide +kernel)

theorem g0_174 : Slice (root cfg vals data 0) 174 176 :=
  geometry cfg vals data 0 174 2 (by decide +kernel)

theorem g0_176 : Slice (root cfg vals data 0) 176 178 :=
  geometry cfg vals data 0 176 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
