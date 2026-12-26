import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_69 : Slice (root cfg vals data 4) 69 70 :=
  geometry cfg vals data 4 69 1 (by decide +kernel)

theorem g4_70 : Slice (root cfg vals data 4) 70 71 :=
  geometry cfg vals data 4 70 1 (by decide +kernel)

theorem g4_71 : Slice (root cfg vals data 4) 71 74 :=
  geometry cfg vals data 4 71 3 (by decide +kernel)

theorem g4_74 : Slice (root cfg vals data 4) 74 76 :=
  geometry cfg vals data 4 74 2 (by decide +kernel)

theorem g4_76 : Slice (root cfg vals data 4) 76 78 :=
  geometry cfg vals data 4 76 2 (by decide +kernel)

theorem g4_78 : Slice (root cfg vals data 4) 78 82 :=
  geometry cfg vals data 4 78 4 (by decide +kernel)

theorem g4_82 : Slice (root cfg vals data 4) 82 92 :=
  geometry cfg vals data 4 82 10 (by decide +kernel)

theorem g4_92 : Slice (root cfg vals data 4) 92 106 :=
  geometry cfg vals data 4 92 14 (by decide +kernel)

theorem g4_106 : Slice (root cfg vals data 4) 106 124 :=
  geometry cfg vals data 4 106 18 (by decide +kernel)

theorem g4_124 : Slice (root cfg vals data 4) 124 142 :=
  geometry cfg vals data 4 124 18 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
