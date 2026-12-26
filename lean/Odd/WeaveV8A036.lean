import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g21_0 : Slice (root cfg vals data 21) 0 81 :=
  geometry cfg vals data 21 0 81 (by decide +kernel)

theorem g21_81 : Slice (root cfg vals data 21) 81 115 :=
  geometry cfg vals data 21 81 34 (by decide +kernel)

theorem g22_0 : Slice (root cfg vals data 22) 0 111 :=
  geometry cfg vals data 22 0 111 (by decide +kernel)

theorem g22_111 : Slice (root cfg vals data 22) 111 112 :=
  geometry cfg vals data 22 111 1 (by decide +kernel)

theorem g23_0 : Slice (root cfg vals data 23) 0 109 :=
  geometry cfg vals data 23 0 109 (by decide +kernel)

theorem g24_0 : Slice (root cfg vals data 24) 0 106 :=
  geometry cfg vals data 24 0 106 (by decide +kernel)

theorem g25_0 : Slice (root cfg vals data 25) 0 103 :=
  geometry cfg vals data 25 0 103 (by decide +kernel)

theorem g26_0 : Slice (root cfg vals data 26) 0 100 :=
  geometry cfg vals data 26 0 100 (by decide +kernel)

theorem g27_0 : Slice (root cfg vals data 27) 0 97 :=
  geometry cfg vals data 27 0 97 (by decide +kernel)

theorem g28_0 : Slice (root cfg vals data 28) 0 94 :=
  geometry cfg vals data 28 0 94 (by decide +kernel)

theorem g29_0 : Slice (root cfg vals data 29) 0 91 :=
  geometry cfg vals data 29 0 91 (by decide +kernel)

theorem g30_0 : Slice (root cfg vals data 30) 0 88 :=
  geometry cfg vals data 30 0 88 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
