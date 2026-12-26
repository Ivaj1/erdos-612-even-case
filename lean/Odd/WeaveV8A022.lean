import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g7_48 : Slice (root cfg vals data 7) 48 49 :=
  geometry cfg vals data 7 48 1 (by decide +kernel)

theorem g7_49 : Slice (root cfg vals data 7) 49 50 :=
  geometry cfg vals data 7 49 1 (by decide +kernel)

theorem g7_50 : Slice (root cfg vals data 7) 50 51 :=
  geometry cfg vals data 7 50 1 (by decide +kernel)

theorem g7_51 : Slice (root cfg vals data 7) 51 52 :=
  geometry cfg vals data 7 51 1 (by decide +kernel)

theorem g7_52 : Slice (root cfg vals data 7) 52 53 :=
  geometry cfg vals data 7 52 1 (by decide +kernel)

theorem g7_53 : Slice (root cfg vals data 7) 53 54 :=
  geometry cfg vals data 7 53 1 (by decide +kernel)

theorem g7_54 : Slice (root cfg vals data 7) 54 55 :=
  geometry cfg vals data 7 54 1 (by decide +kernel)

theorem g7_55 : Slice (root cfg vals data 7) 55 56 :=
  geometry cfg vals data 7 55 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
