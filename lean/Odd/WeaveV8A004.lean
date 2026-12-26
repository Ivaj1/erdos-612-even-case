import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_142 : Slice (root cfg vals data 0) 142 144 :=
  geometry cfg vals data 0 142 2 (by decide +kernel)

theorem g0_144 : Slice (root cfg vals data 0) 144 146 :=
  geometry cfg vals data 0 144 2 (by decide +kernel)

theorem g0_146 : Slice (root cfg vals data 0) 146 148 :=
  geometry cfg vals data 0 146 2 (by decide +kernel)

theorem g0_148 : Slice (root cfg vals data 0) 148 150 :=
  geometry cfg vals data 0 148 2 (by decide +kernel)

theorem g0_150 : Slice (root cfg vals data 0) 150 152 :=
  geometry cfg vals data 0 150 2 (by decide +kernel)

theorem g0_152 : Slice (root cfg vals data 0) 152 154 :=
  geometry cfg vals data 0 152 2 (by decide +kernel)

theorem g0_154 : Slice (root cfg vals data 0) 154 156 :=
  geometry cfg vals data 0 154 2 (by decide +kernel)

theorem g0_156 : Slice (root cfg vals data 0) 156 158 :=
  geometry cfg vals data 0 156 2 (by decide +kernel)

theorem g0_158 : Slice (root cfg vals data 0) 158 160 :=
  geometry cfg vals data 0 158 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
