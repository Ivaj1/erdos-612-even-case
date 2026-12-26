import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g7_56 : Slice (root cfg vals data 7) 56 67 :=
  geometry cfg vals data 7 56 11 (by decide +kernel)

theorem g7_67 : Slice (root cfg vals data 7) 67 81 :=
  geometry cfg vals data 7 67 14 (by decide +kernel)

theorem g7_81 : Slice (root cfg vals data 7) 81 132 :=
  geometry cfg vals data 7 81 51 (by decide +kernel)

theorem g7_132 : Slice (root cfg vals data 7) 132 149 :=
  geometry cfg vals data 7 132 17 (by decide +kernel)

theorem g7_149 : Slice (root cfg vals data 7) 149 157 :=
  geometry cfg vals data 7 149 8 (by decide +kernel)

theorem g8_0 : Slice (root cfg vals data 8) 0 35 :=
  geometry cfg vals data 8 0 35 (by decide +kernel)

theorem g8_35 : Slice (root cfg vals data 8) 35 36 :=
  geometry cfg vals data 8 35 1 (by decide +kernel)

theorem g8_36 : Slice (root cfg vals data 8) 36 37 :=
  geometry cfg vals data 8 36 1 (by decide +kernel)

theorem g8_37 : Slice (root cfg vals data 8) 37 38 :=
  geometry cfg vals data 8 37 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
