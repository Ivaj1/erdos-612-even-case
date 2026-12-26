import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g5_58 : Slice (root cfg vals data 5) 58 59 :=
  geometry cfg vals data 5 58 1 (by decide +kernel)

theorem g5_59 : Slice (root cfg vals data 5) 59 60 :=
  geometry cfg vals data 5 59 1 (by decide +kernel)

theorem g5_60 : Slice (root cfg vals data 5) 60 61 :=
  geometry cfg vals data 5 60 1 (by decide +kernel)

theorem g5_61 : Slice (root cfg vals data 5) 61 62 :=
  geometry cfg vals data 5 61 1 (by decide +kernel)

theorem g5_62 : Slice (root cfg vals data 5) 62 63 :=
  geometry cfg vals data 5 62 1 (by decide +kernel)

theorem g5_63 : Slice (root cfg vals data 5) 63 64 :=
  geometry cfg vals data 5 63 1 (by decide +kernel)

theorem g5_64 : Slice (root cfg vals data 5) 64 66 :=
  geometry cfg vals data 5 64 2 (by decide +kernel)

theorem g5_66 : Slice (root cfg vals data 5) 66 69 :=
  geometry cfg vals data 5 66 3 (by decide +kernel)

theorem g5_69 : Slice (root cfg vals data 5) 69 79 :=
  geometry cfg vals data 5 69 10 (by decide +kernel)

theorem g5_79 : Slice (root cfg vals data 5) 79 93 :=
  geometry cfg vals data 5 79 14 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
