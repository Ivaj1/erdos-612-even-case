import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g8_47 : Slice (root cfg vals data 8) 47 48 :=
  geometry cfg vals data 8 47 1 (by decide +kernel)

theorem g8_48 : Slice (root cfg vals data 8) 48 49 :=
  geometry cfg vals data 8 48 1 (by decide +kernel)

theorem g8_49 : Slice (root cfg vals data 8) 49 50 :=
  geometry cfg vals data 8 49 1 (by decide +kernel)

theorem g8_50 : Slice (root cfg vals data 8) 50 52 :=
  geometry cfg vals data 8 50 2 (by decide +kernel)

theorem g8_52 : Slice (root cfg vals data 8) 52 64 :=
  geometry cfg vals data 8 52 12 (by decide +kernel)

theorem g8_64 : Slice (root cfg vals data 8) 64 78 :=
  geometry cfg vals data 8 64 14 (by decide +kernel)

theorem g8_78 : Slice (root cfg vals data 8) 78 153 :=
  geometry cfg vals data 8 78 75 (by decide +kernel)

theorem g8_153 : Slice (root cfg vals data 8) 153 154 :=
  geometry cfg vals data 8 153 1 (by decide +kernel)

theorem g9_0 : Slice (root cfg vals data 9) 0 30 :=
  geometry cfg vals data 9 0 30 (by decide +kernel)

theorem g9_30 : Slice (root cfg vals data 9) 30 32 :=
  geometry cfg vals data 9 30 2 (by decide +kernel)

theorem g9_32 : Slice (root cfg vals data 9) 32 33 :=
  geometry cfg vals data 9 32 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
