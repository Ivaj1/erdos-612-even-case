import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g14_14 : Slice (root cfg vals data 14) 14 15 :=
  geometry cfg vals data 14 14 1 (by decide +kernel)

theorem g14_15 : Slice (root cfg vals data 14) 15 16 :=
  geometry cfg vals data 14 15 1 (by decide +kernel)

theorem g14_16 : Slice (root cfg vals data 14) 16 17 :=
  geometry cfg vals data 14 16 1 (by decide +kernel)

theorem g14_17 : Slice (root cfg vals data 14) 17 20 :=
  geometry cfg vals data 14 17 3 (by decide +kernel)

theorem g14_20 : Slice (root cfg vals data 14) 20 38 :=
  geometry cfg vals data 14 20 18 (by decide +kernel)

theorem g14_38 : Slice (root cfg vals data 14) 38 136 :=
  geometry cfg vals data 14 38 98 (by decide +kernel)

theorem g15_0 : Slice (root cfg vals data 15) 0 5 :=
  geometry cfg vals data 15 0 5 (by decide +kernel)

theorem g15_5 : Slice (root cfg vals data 15) 5 6 :=
  geometry cfg vals data 15 5 1 (by decide +kernel)

theorem g15_6 : Slice (root cfg vals data 15) 6 7 :=
  geometry cfg vals data 15 6 1 (by decide +kernel)

theorem g15_7 : Slice (root cfg vals data 15) 7 8 :=
  geometry cfg vals data 15 7 1 (by decide +kernel)

theorem g15_8 : Slice (root cfg vals data 15) 8 9 :=
  geometry cfg vals data 15 8 1 (by decide +kernel)

theorem g15_9 : Slice (root cfg vals data 15) 9 11 :=
  geometry cfg vals data 15 9 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
