import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_82 : Slice (root cfg vals data 3) 82 84 :=
  geometry cfg vals data 3 82 2 (by decide +kernel)

theorem g3_84 : Slice (root cfg vals data 3) 84 86 :=
  geometry cfg vals data 3 84 2 (by decide +kernel)

theorem g3_86 : Slice (root cfg vals data 3) 86 90 :=
  geometry cfg vals data 3 86 4 (by decide +kernel)

theorem g3_90 : Slice (root cfg vals data 3) 90 104 :=
  geometry cfg vals data 3 90 14 (by decide +kernel)

theorem g3_104 : Slice (root cfg vals data 3) 104 132 :=
  geometry cfg vals data 3 104 28 (by decide +kernel)

theorem g3_132 : Slice (root cfg vals data 3) 132 168 :=
  geometry cfg vals data 3 132 36 (by decide +kernel)

theorem g3_168 : Slice (root cfg vals data 3) 168 169 :=
  geometry cfg vals data 3 168 1 (by decide +kernel)

theorem g4_0 : Slice (root cfg vals data 4) 0 58 :=
  geometry cfg vals data 4 0 58 (by decide +kernel)

theorem g4_58 : Slice (root cfg vals data 4) 58 59 :=
  geometry cfg vals data 4 58 1 (by decide +kernel)

theorem g4_59 : Slice (root cfg vals data 4) 59 60 :=
  geometry cfg vals data 4 59 1 (by decide +kernel)

theorem g4_60 : Slice (root cfg vals data 4) 60 61 :=
  geometry cfg vals data 4 60 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
