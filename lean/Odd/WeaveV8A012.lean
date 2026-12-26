import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_73 : Slice (root cfg vals data 3) 73 74 :=
  geometry cfg vals data 3 73 1 (by decide +kernel)

theorem g3_74 : Slice (root cfg vals data 3) 74 75 :=
  geometry cfg vals data 3 74 1 (by decide +kernel)

theorem g3_75 : Slice (root cfg vals data 3) 75 76 :=
  geometry cfg vals data 3 75 1 (by decide +kernel)

theorem g3_76 : Slice (root cfg vals data 3) 76 77 :=
  geometry cfg vals data 3 76 1 (by decide +kernel)

theorem g3_77 : Slice (root cfg vals data 3) 77 78 :=
  geometry cfg vals data 3 77 1 (by decide +kernel)

theorem g3_78 : Slice (root cfg vals data 3) 78 79 :=
  geometry cfg vals data 3 78 1 (by decide +kernel)

theorem g3_79 : Slice (root cfg vals data 3) 79 80 :=
  geometry cfg vals data 3 79 1 (by decide +kernel)

theorem g3_80 : Slice (root cfg vals data 3) 80 81 :=
  geometry cfg vals data 3 80 1 (by decide +kernel)

theorem g3_81 : Slice (root cfg vals data 3) 81 82 :=
  geometry cfg vals data 3 81 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
