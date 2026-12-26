import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_61 : Slice (root cfg vals data 4) 61 62 :=
  geometry cfg vals data 4 61 1 (by decide +kernel)

theorem g4_62 : Slice (root cfg vals data 4) 62 63 :=
  geometry cfg vals data 4 62 1 (by decide +kernel)

theorem g4_63 : Slice (root cfg vals data 4) 63 64 :=
  geometry cfg vals data 4 63 1 (by decide +kernel)

theorem g4_64 : Slice (root cfg vals data 4) 64 65 :=
  geometry cfg vals data 4 64 1 (by decide +kernel)

theorem g4_65 : Slice (root cfg vals data 4) 65 66 :=
  geometry cfg vals data 4 65 1 (by decide +kernel)

theorem g4_66 : Slice (root cfg vals data 4) 66 67 :=
  geometry cfg vals data 4 66 1 (by decide +kernel)

theorem g4_67 : Slice (root cfg vals data 4) 67 68 :=
  geometry cfg vals data 4 67 1 (by decide +kernel)

theorem g4_68 : Slice (root cfg vals data 4) 68 69 :=
  geometry cfg vals data 4 68 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
