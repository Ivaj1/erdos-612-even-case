import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g6_49 : Slice (root cfg vals data 6) 49 50 :=
  geometry cfg vals data 6 49 1 (by decide +kernel)

theorem g6_50 : Slice (root cfg vals data 6) 50 51 :=
  geometry cfg vals data 6 50 1 (by decide +kernel)

theorem g6_51 : Slice (root cfg vals data 6) 51 52 :=
  geometry cfg vals data 6 51 1 (by decide +kernel)

theorem g6_52 : Slice (root cfg vals data 6) 52 53 :=
  geometry cfg vals data 6 52 1 (by decide +kernel)

theorem g6_53 : Slice (root cfg vals data 6) 53 54 :=
  geometry cfg vals data 6 53 1 (by decide +kernel)

theorem g6_54 : Slice (root cfg vals data 6) 54 55 :=
  geometry cfg vals data 6 54 1 (by decide +kernel)

theorem g6_55 : Slice (root cfg vals data 6) 55 56 :=
  geometry cfg vals data 6 55 1 (by decide +kernel)

theorem g6_56 : Slice (root cfg vals data 6) 56 57 :=
  geometry cfg vals data 6 56 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
