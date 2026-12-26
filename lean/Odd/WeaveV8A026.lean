import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g9_33 : Slice (root cfg vals data 9) 33 34 :=
  geometry cfg vals data 9 33 1 (by decide +kernel)

theorem g9_34 : Slice (root cfg vals data 9) 34 35 :=
  geometry cfg vals data 9 34 1 (by decide +kernel)

theorem g9_35 : Slice (root cfg vals data 9) 35 36 :=
  geometry cfg vals data 9 35 1 (by decide +kernel)

theorem g9_36 : Slice (root cfg vals data 9) 36 37 :=
  geometry cfg vals data 9 36 1 (by decide +kernel)

theorem g9_37 : Slice (root cfg vals data 9) 37 38 :=
  geometry cfg vals data 9 37 1 (by decide +kernel)

theorem g9_38 : Slice (root cfg vals data 9) 38 39 :=
  geometry cfg vals data 9 38 1 (by decide +kernel)

theorem g9_39 : Slice (root cfg vals data 9) 39 40 :=
  geometry cfg vals data 9 39 1 (by decide +kernel)

theorem g9_40 : Slice (root cfg vals data 9) 40 41 :=
  geometry cfg vals data 9 40 1 (by decide +kernel)

theorem g9_41 : Slice (root cfg vals data 9) 41 44 :=
  geometry cfg vals data 9 41 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
