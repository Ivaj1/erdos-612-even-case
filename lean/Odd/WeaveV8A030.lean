import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g11_46 : Slice (root cfg vals data 11) 46 85 :=
  geometry cfg vals data 11 46 39 (by decide +kernel)

theorem g11_85 : Slice (root cfg vals data 11) 85 145 :=
  geometry cfg vals data 11 85 60 (by decide +kernel)

theorem g12_0 : Slice (root cfg vals data 12) 0 17 :=
  geometry cfg vals data 12 0 17 (by decide +kernel)

theorem g12_17 : Slice (root cfg vals data 12) 17 19 :=
  geometry cfg vals data 12 17 2 (by decide +kernel)

theorem g12_19 : Slice (root cfg vals data 12) 19 20 :=
  geometry cfg vals data 12 19 1 (by decide +kernel)

theorem g12_20 : Slice (root cfg vals data 12) 20 21 :=
  geometry cfg vals data 12 20 1 (by decide +kernel)

theorem g12_21 : Slice (root cfg vals data 12) 21 22 :=
  geometry cfg vals data 12 21 1 (by decide +kernel)

theorem g12_22 : Slice (root cfg vals data 12) 22 23 :=
  geometry cfg vals data 12 22 1 (by decide +kernel)

theorem g12_23 : Slice (root cfg vals data 12) 23 24 :=
  geometry cfg vals data 12 23 1 (by decide +kernel)

theorem g12_24 : Slice (root cfg vals data 12) 24 25 :=
  geometry cfg vals data 12 24 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
