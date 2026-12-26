import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_63 : Slice (root cfg vals data 3) 63 65 :=
  geometry cfg vals data 3 63 2 (by decide +kernel)

theorem g3_65 : Slice (root cfg vals data 3) 65 66 :=
  geometry cfg vals data 3 65 1 (by decide +kernel)

theorem g3_66 : Slice (root cfg vals data 3) 66 67 :=
  geometry cfg vals data 3 66 1 (by decide +kernel)

theorem g3_67 : Slice (root cfg vals data 3) 67 68 :=
  geometry cfg vals data 3 67 1 (by decide +kernel)

theorem g3_68 : Slice (root cfg vals data 3) 68 69 :=
  geometry cfg vals data 3 68 1 (by decide +kernel)

theorem g3_69 : Slice (root cfg vals data 3) 69 70 :=
  geometry cfg vals data 3 69 1 (by decide +kernel)

theorem g3_70 : Slice (root cfg vals data 3) 70 71 :=
  geometry cfg vals data 3 70 1 (by decide +kernel)

theorem g3_71 : Slice (root cfg vals data 3) 71 72 :=
  geometry cfg vals data 3 71 1 (by decide +kernel)

theorem g3_72 : Slice (root cfg vals data 3) 72 73 :=
  geometry cfg vals data 3 72 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
