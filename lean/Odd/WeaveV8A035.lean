import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g16_22 : Slice (root cfg vals data 16) 22 129 :=
  geometry cfg vals data 16 22 107 (by decide +kernel)

theorem g16_129 : Slice (root cfg vals data 16) 129 130 :=
  geometry cfg vals data 16 129 1 (by decide +kernel)

theorem g17_0 : Slice (root cfg vals data 17) 0 2 :=
  geometry cfg vals data 17 0 2 (by decide +kernel)

theorem g17_2 : Slice (root cfg vals data 17) 2 4 :=
  geometry cfg vals data 17 2 2 (by decide +kernel)

theorem g17_4 : Slice (root cfg vals data 17) 4 15 :=
  geometry cfg vals data 17 4 11 (by decide +kernel)

theorem g17_15 : Slice (root cfg vals data 17) 15 117 :=
  geometry cfg vals data 17 15 102 (by decide +kernel)

theorem g17_117 : Slice (root cfg vals data 17) 117 127 :=
  geometry cfg vals data 17 117 10 (by decide +kernel)

theorem g18_0 : Slice (root cfg vals data 18) 0 15 :=
  geometry cfg vals data 18 0 15 (by decide +kernel)

theorem g18_15 : Slice (root cfg vals data 18) 15 124 :=
  geometry cfg vals data 18 15 109 (by decide +kernel)

theorem g19_0 : Slice (root cfg vals data 19) 0 72 :=
  geometry cfg vals data 19 0 72 (by decide +kernel)

theorem g19_72 : Slice (root cfg vals data 19) 72 121 :=
  geometry cfg vals data 19 72 49 (by decide +kernel)

theorem g20_0 : Slice (root cfg vals data 20) 0 93 :=
  geometry cfg vals data 20 0 93 (by decide +kernel)

theorem g20_93 : Slice (root cfg vals data 20) 93 118 :=
  geometry cfg vals data 20 93 25 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
