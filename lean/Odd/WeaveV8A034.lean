import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g15_11 : Slice (root cfg vals data 15) 11 12 :=
  geometry cfg vals data 15 11 1 (by decide +kernel)

theorem g15_12 : Slice (root cfg vals data 15) 12 13 :=
  geometry cfg vals data 15 12 1 (by decide +kernel)

theorem g15_13 : Slice (root cfg vals data 15) 13 27 :=
  geometry cfg vals data 15 13 14 (by decide +kernel)

theorem g15_27 : Slice (root cfg vals data 15) 27 111 :=
  geometry cfg vals data 15 27 84 (by decide +kernel)

theorem g15_111 : Slice (root cfg vals data 15) 111 133 :=
  geometry cfg vals data 15 111 22 (by decide +kernel)

theorem g16_0 : Slice (root cfg vals data 16) 0 2 :=
  geometry cfg vals data 16 0 2 (by decide +kernel)

theorem g16_2 : Slice (root cfg vals data 16) 2 3 :=
  geometry cfg vals data 16 2 1 (by decide +kernel)

theorem g16_3 : Slice (root cfg vals data 16) 3 4 :=
  geometry cfg vals data 16 3 1 (by decide +kernel)

theorem g16_4 : Slice (root cfg vals data 16) 4 5 :=
  geometry cfg vals data 16 4 1 (by decide +kernel)

theorem g16_5 : Slice (root cfg vals data 16) 5 7 :=
  geometry cfg vals data 16 5 2 (by decide +kernel)

theorem g16_7 : Slice (root cfg vals data 16) 7 9 :=
  geometry cfg vals data 16 7 2 (by decide +kernel)

theorem g16_9 : Slice (root cfg vals data 16) 9 22 :=
  geometry cfg vals data 16 9 13 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
