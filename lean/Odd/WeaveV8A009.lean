import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g2_75 : Slice (root cfg vals data 2) 75 76 :=
  geometry cfg vals data 2 75 1 (by decide +kernel)

theorem g2_76 : Slice (root cfg vals data 2) 76 77 :=
  geometry cfg vals data 2 76 1 (by decide +kernel)

theorem g2_77 : Slice (root cfg vals data 2) 77 78 :=
  geometry cfg vals data 2 77 1 (by decide +kernel)

theorem g2_78 : Slice (root cfg vals data 2) 78 79 :=
  geometry cfg vals data 2 78 1 (by decide +kernel)

theorem g2_79 : Slice (root cfg vals data 2) 79 80 :=
  geometry cfg vals data 2 79 1 (by decide +kernel)

theorem g2_80 : Slice (root cfg vals data 2) 80 81 :=
  geometry cfg vals data 2 80 1 (by decide +kernel)

theorem g2_81 : Slice (root cfg vals data 2) 81 82 :=
  geometry cfg vals data 2 81 1 (by decide +kernel)

theorem g2_82 : Slice (root cfg vals data 2) 82 83 :=
  geometry cfg vals data 2 82 1 (by decide +kernel)

theorem g2_83 : Slice (root cfg vals data 2) 83 84 :=
  geometry cfg vals data 2 83 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
