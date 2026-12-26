import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g45_0 : Slice (root cfg vals data 45) 0 43 :=
  geometry cfg vals data 45 0 43 (by decide +kernel)

theorem g46_0 : Slice (root cfg vals data 46) 0 40 :=
  geometry cfg vals data 46 0 40 (by decide +kernel)

theorem g47_0 : Slice (root cfg vals data 47) 0 37 :=
  geometry cfg vals data 47 0 37 (by decide +kernel)

theorem g48_0 : Slice (root cfg vals data 48) 0 34 :=
  geometry cfg vals data 48 0 34 (by decide +kernel)

theorem g49_0 : Slice (root cfg vals data 49) 0 31 :=
  geometry cfg vals data 49 0 31 (by decide +kernel)

theorem g50_0 : Slice (root cfg vals data 50) 0 28 :=
  geometry cfg vals data 50 0 28 (by decide +kernel)

theorem g51_0 : Slice (root cfg vals data 51) 0 25 :=
  geometry cfg vals data 51 0 25 (by decide +kernel)

theorem g52_0 : Slice (root cfg vals data 52) 0 22 :=
  geometry cfg vals data 52 0 22 (by decide +kernel)

theorem g53_0 : Slice (root cfg vals data 53) 0 19 :=
  geometry cfg vals data 53 0 19 (by decide +kernel)

theorem g54_0 : Slice (root cfg vals data 54) 0 16 :=
  geometry cfg vals data 54 0 16 (by decide +kernel)

theorem g55_0 : Slice (root cfg vals data 55) 0 13 :=
  geometry cfg vals data 55 0 13 (by decide +kernel)

theorem g56_0 : Slice (root cfg vals data 56) 0 10 :=
  geometry cfg vals data 56 0 10 (by decide +kernel)

theorem g57_0 : Slice (root cfg vals data 57) 0 7 :=
  geometry cfg vals data 57 0 7 (by decide +kernel)

theorem g58_0 : Slice (root cfg vals data 58) 0 4 :=
  geometry cfg vals data 58 0 4 (by decide +kernel)

theorem g59_0 : Slice (root cfg vals data 59) 0 1 :=
  geometry cfg vals data 59 0 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
