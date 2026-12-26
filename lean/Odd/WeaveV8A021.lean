import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g7_40 : Slice (root cfg vals data 7) 40 41 :=
  geometry cfg vals data 7 40 1 (by decide +kernel)

theorem g7_41 : Slice (root cfg vals data 7) 41 42 :=
  geometry cfg vals data 7 41 1 (by decide +kernel)

theorem g7_42 : Slice (root cfg vals data 7) 42 43 :=
  geometry cfg vals data 7 42 1 (by decide +kernel)

theorem g7_43 : Slice (root cfg vals data 7) 43 44 :=
  geometry cfg vals data 7 43 1 (by decide +kernel)

theorem g7_44 : Slice (root cfg vals data 7) 44 45 :=
  geometry cfg vals data 7 44 1 (by decide +kernel)

theorem g7_45 : Slice (root cfg vals data 7) 45 46 :=
  geometry cfg vals data 7 45 1 (by decide +kernel)

theorem g7_46 : Slice (root cfg vals data 7) 46 47 :=
  geometry cfg vals data 7 46 1 (by decide +kernel)

theorem g7_47 : Slice (root cfg vals data 7) 47 48 :=
  geometry cfg vals data 7 47 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
