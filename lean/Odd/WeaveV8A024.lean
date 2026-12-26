import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g8_38 : Slice (root cfg vals data 8) 38 39 :=
  geometry cfg vals data 8 38 1 (by decide +kernel)

theorem g8_39 : Slice (root cfg vals data 8) 39 40 :=
  geometry cfg vals data 8 39 1 (by decide +kernel)

theorem g8_40 : Slice (root cfg vals data 8) 40 41 :=
  geometry cfg vals data 8 40 1 (by decide +kernel)

theorem g8_41 : Slice (root cfg vals data 8) 41 42 :=
  geometry cfg vals data 8 41 1 (by decide +kernel)

theorem g8_42 : Slice (root cfg vals data 8) 42 43 :=
  geometry cfg vals data 8 42 1 (by decide +kernel)

theorem g8_43 : Slice (root cfg vals data 8) 43 44 :=
  geometry cfg vals data 8 43 1 (by decide +kernel)

theorem g8_44 : Slice (root cfg vals data 8) 44 45 :=
  geometry cfg vals data 8 44 1 (by decide +kernel)

theorem g8_45 : Slice (root cfg vals data 8) 45 46 :=
  geometry cfg vals data 8 45 1 (by decide +kernel)

theorem g8_46 : Slice (root cfg vals data 8) 46 47 :=
  geometry cfg vals data 8 46 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
