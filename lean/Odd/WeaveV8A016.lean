import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_142 : Slice (root cfg vals data 4) 142 163 :=
  geometry cfg vals data 4 142 21 (by decide +kernel)

theorem g4_163 : Slice (root cfg vals data 4) 163 166 :=
  geometry cfg vals data 4 163 3 (by decide +kernel)

theorem g5_0 : Slice (root cfg vals data 5) 0 49 :=
  geometry cfg vals data 5 0 49 (by decide +kernel)

theorem g5_49 : Slice (root cfg vals data 5) 49 51 :=
  geometry cfg vals data 5 49 2 (by decide +kernel)

theorem g5_51 : Slice (root cfg vals data 5) 51 52 :=
  geometry cfg vals data 5 51 1 (by decide +kernel)

theorem g5_52 : Slice (root cfg vals data 5) 52 53 :=
  geometry cfg vals data 5 52 1 (by decide +kernel)

theorem g5_53 : Slice (root cfg vals data 5) 53 54 :=
  geometry cfg vals data 5 53 1 (by decide +kernel)

theorem g5_54 : Slice (root cfg vals data 5) 54 55 :=
  geometry cfg vals data 5 54 1 (by decide +kernel)

theorem g5_55 : Slice (root cfg vals data 5) 55 56 :=
  geometry cfg vals data 5 55 1 (by decide +kernel)

theorem g5_56 : Slice (root cfg vals data 5) 56 57 :=
  geometry cfg vals data 5 56 1 (by decide +kernel)

theorem g5_57 : Slice (root cfg vals data 5) 57 58 :=
  geometry cfg vals data 5 57 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
