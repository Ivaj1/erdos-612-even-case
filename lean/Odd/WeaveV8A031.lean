import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g12_25 : Slice (root cfg vals data 12) 25 26 :=
  geometry cfg vals data 12 25 1 (by decide +kernel)

theorem g12_26 : Slice (root cfg vals data 12) 26 27 :=
  geometry cfg vals data 12 26 1 (by decide +kernel)

theorem g12_27 : Slice (root cfg vals data 12) 27 30 :=
  geometry cfg vals data 12 27 3 (by decide +kernel)

theorem g12_30 : Slice (root cfg vals data 12) 30 49 :=
  geometry cfg vals data 12 30 19 (by decide +kernel)

theorem g12_49 : Slice (root cfg vals data 12) 49 142 :=
  geometry cfg vals data 12 49 93 (by decide +kernel)

theorem g13_0 : Slice (root cfg vals data 13) 0 13 :=
  geometry cfg vals data 13 0 13 (by decide +kernel)

theorem g13_13 : Slice (root cfg vals data 13) 13 15 :=
  geometry cfg vals data 13 13 2 (by decide +kernel)

theorem g13_15 : Slice (root cfg vals data 13) 15 16 :=
  geometry cfg vals data 13 15 1 (by decide +kernel)

theorem g13_16 : Slice (root cfg vals data 13) 16 17 :=
  geometry cfg vals data 13 16 1 (by decide +kernel)

theorem g13_17 : Slice (root cfg vals data 13) 17 18 :=
  geometry cfg vals data 13 17 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
