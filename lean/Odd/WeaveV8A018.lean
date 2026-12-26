import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g5_93 : Slice (root cfg vals data 5) 93 110 :=
  geometry cfg vals data 5 93 17 (by decide +kernel)

theorem g5_110 : Slice (root cfg vals data 5) 110 136 :=
  geometry cfg vals data 5 110 26 (by decide +kernel)

theorem g5_136 : Slice (root cfg vals data 5) 136 150 :=
  geometry cfg vals data 5 136 14 (by decide +kernel)

theorem g5_150 : Slice (root cfg vals data 5) 150 162 :=
  geometry cfg vals data 5 150 12 (by decide +kernel)

theorem g5_162 : Slice (root cfg vals data 5) 162 163 :=
  geometry cfg vals data 5 162 1 (by decide +kernel)

theorem g6_0 : Slice (root cfg vals data 6) 0 43 :=
  geometry cfg vals data 6 0 43 (by decide +kernel)

theorem g6_43 : Slice (root cfg vals data 6) 43 45 :=
  geometry cfg vals data 6 43 2 (by decide +kernel)

theorem g6_45 : Slice (root cfg vals data 6) 45 46 :=
  geometry cfg vals data 6 45 1 (by decide +kernel)

theorem g6_46 : Slice (root cfg vals data 6) 46 47 :=
  geometry cfg vals data 6 46 1 (by decide +kernel)

theorem g6_47 : Slice (root cfg vals data 6) 47 48 :=
  geometry cfg vals data 6 47 1 (by decide +kernel)

theorem g6_48 : Slice (root cfg vals data 6) 48 49 :=
  geometry cfg vals data 6 48 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
