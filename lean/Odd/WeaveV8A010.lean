import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g2_84 : Slice (root cfg vals data 2) 84 85 :=
  geometry cfg vals data 2 84 1 (by decide +kernel)

theorem g2_85 : Slice (root cfg vals data 2) 85 86 :=
  geometry cfg vals data 2 85 1 (by decide +kernel)

theorem g2_86 : Slice (root cfg vals data 2) 86 87 :=
  geometry cfg vals data 2 86 1 (by decide +kernel)

theorem g2_87 : Slice (root cfg vals data 2) 87 88 :=
  geometry cfg vals data 2 87 1 (by decide +kernel)

theorem g2_88 : Slice (root cfg vals data 2) 88 89 :=
  geometry cfg vals data 2 88 1 (by decide +kernel)

theorem g2_89 : Slice (root cfg vals data 2) 89 92 :=
  geometry cfg vals data 2 89 3 (by decide +kernel)

theorem g2_92 : Slice (root cfg vals data 2) 92 96 :=
  geometry cfg vals data 2 92 4 (by decide +kernel)

theorem g2_96 : Slice (root cfg vals data 2) 96 119 :=
  geometry cfg vals data 2 96 23 (by decide +kernel)

theorem g2_119 : Slice (root cfg vals data 2) 119 171 :=
  geometry cfg vals data 2 119 52 (by decide +kernel)

theorem g2_171 : Slice (root cfg vals data 2) 171 172 :=
  geometry cfg vals data 2 171 1 (by decide +kernel)

theorem g3_0 : Slice (root cfg vals data 3) 0 63 :=
  geometry cfg vals data 3 0 63 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
