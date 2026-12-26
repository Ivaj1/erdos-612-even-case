import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g10_32 : Slice (root cfg vals data 10) 32 33 :=
  geometry cfg vals data 10 32 1 (by decide +kernel)

theorem g10_33 : Slice (root cfg vals data 10) 33 34 :=
  geometry cfg vals data 10 33 1 (by decide +kernel)

theorem g10_34 : Slice (root cfg vals data 10) 34 35 :=
  geometry cfg vals data 10 34 1 (by decide +kernel)

theorem g10_35 : Slice (root cfg vals data 10) 35 36 :=
  geometry cfg vals data 10 35 1 (by decide +kernel)

theorem g10_36 : Slice (root cfg vals data 10) 36 39 :=
  geometry cfg vals data 10 36 3 (by decide +kernel)

theorem g10_39 : Slice (root cfg vals data 10) 39 58 :=
  geometry cfg vals data 10 39 19 (by decide +kernel)

theorem g10_58 : Slice (root cfg vals data 10) 58 142 :=
  geometry cfg vals data 10 58 84 (by decide +kernel)

theorem g10_142 : Slice (root cfg vals data 10) 142 148 :=
  geometry cfg vals data 10 142 6 (by decide +kernel)

theorem g11_0 : Slice (root cfg vals data 11) 0 21 :=
  geometry cfg vals data 11 0 21 (by decide +kernel)

theorem g11_21 : Slice (root cfg vals data 11) 21 23 :=
  geometry cfg vals data 11 21 2 (by decide +kernel)

theorem g11_23 : Slice (root cfg vals data 11) 23 24 :=
  geometry cfg vals data 11 23 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
