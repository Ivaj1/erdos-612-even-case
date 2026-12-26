import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_101 : Slice (root cfg vals data 1) 101 110 :=
  geometry cfg vals data 1 101 9 (by decide +kernel)

theorem g1_110 : Slice (root cfg vals data 1) 110 124 :=
  geometry cfg vals data 1 110 14 (by decide +kernel)

theorem g1_124 : Slice (root cfg vals data 1) 124 138 :=
  geometry cfg vals data 1 124 14 (by decide +kernel)

theorem g1_138 : Slice (root cfg vals data 1) 138 152 :=
  geometry cfg vals data 1 138 14 (by decide +kernel)

theorem g1_152 : Slice (root cfg vals data 1) 152 166 :=
  geometry cfg vals data 1 152 14 (by decide +kernel)

theorem g1_166 : Slice (root cfg vals data 1) 166 175 :=
  geometry cfg vals data 1 166 9 (by decide +kernel)

theorem g2_0 : Slice (root cfg vals data 2) 0 68 :=
  geometry cfg vals data 2 0 68 (by decide +kernel)

theorem g2_68 : Slice (root cfg vals data 2) 68 73 :=
  geometry cfg vals data 2 68 5 (by decide +kernel)

theorem g2_73 : Slice (root cfg vals data 2) 73 74 :=
  geometry cfg vals data 2 73 1 (by decide +kernel)

theorem g2_74 : Slice (root cfg vals data 2) 74 75 :=
  geometry cfg vals data 2 74 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
