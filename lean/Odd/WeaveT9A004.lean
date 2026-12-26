import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_168 : Slice (root cfg vals data 0) 168 169 :=
  geometry cfg vals data 0 168 1 (by decide +kernel)

theorem g0_169 : Slice (root cfg vals data 0) 169 170 :=
  geometry cfg vals data 0 169 1 (by decide +kernel)

theorem g0_170 : Slice (root cfg vals data 0) 170 171 :=
  geometry cfg vals data 0 170 1 (by decide +kernel)

theorem g0_171 : Slice (root cfg vals data 0) 171 172 :=
  geometry cfg vals data 0 171 1 (by decide +kernel)

theorem g0_172 : Slice (root cfg vals data 0) 172 173 :=
  geometry cfg vals data 0 172 1 (by decide +kernel)

theorem g0_173 : Slice (root cfg vals data 0) 173 174 :=
  geometry cfg vals data 0 173 1 (by decide +kernel)

theorem g0_174 : Slice (root cfg vals data 0) 174 175 :=
  geometry cfg vals data 0 174 1 (by decide +kernel)

theorem g0_175 : Slice (root cfg vals data 0) 175 176 :=
  geometry cfg vals data 0 175 1 (by decide +kernel)

theorem g0_176 : Slice (root cfg vals data 0) 176 177 :=
  geometry cfg vals data 0 176 1 (by decide +kernel)

theorem g0_177 : Slice (root cfg vals data 0) 177 178 :=
  geometry cfg vals data 0 177 1 (by decide +kernel)

theorem g1_0 : Slice (root cfg vals data 1) 0 88 :=
  geometry cfg vals data 1 0 88 (by decide +kernel)

end E612.Odd.Weave.T9
