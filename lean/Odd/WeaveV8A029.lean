import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g11_24 : Slice (root cfg vals data 11) 24 25 :=
  geometry cfg vals data 11 24 1 (by decide +kernel)

theorem g11_25 : Slice (root cfg vals data 11) 25 26 :=
  geometry cfg vals data 11 25 1 (by decide +kernel)

theorem g11_26 : Slice (root cfg vals data 11) 26 27 :=
  geometry cfg vals data 11 26 1 (by decide +kernel)

theorem g11_27 : Slice (root cfg vals data 11) 27 28 :=
  geometry cfg vals data 11 27 1 (by decide +kernel)

theorem g11_28 : Slice (root cfg vals data 11) 28 29 :=
  geometry cfg vals data 11 28 1 (by decide +kernel)

theorem g11_29 : Slice (root cfg vals data 11) 29 30 :=
  geometry cfg vals data 11 29 1 (by decide +kernel)

theorem g11_30 : Slice (root cfg vals data 11) 30 31 :=
  geometry cfg vals data 11 30 1 (by decide +kernel)

theorem g11_31 : Slice (root cfg vals data 11) 31 32 :=
  geometry cfg vals data 11 31 1 (by decide +kernel)

theorem g11_32 : Slice (root cfg vals data 11) 32 46 :=
  geometry cfg vals data 11 32 14 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
