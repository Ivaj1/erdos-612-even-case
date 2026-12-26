import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g31_0 : Slice (root cfg vals data 31) 0 85 :=
  geometry cfg vals data 31 0 85 (by decide +kernel)

theorem g32_0 : Slice (root cfg vals data 32) 0 82 :=
  geometry cfg vals data 32 0 82 (by decide +kernel)

theorem g33_0 : Slice (root cfg vals data 33) 0 79 :=
  geometry cfg vals data 33 0 79 (by decide +kernel)

theorem g34_0 : Slice (root cfg vals data 34) 0 76 :=
  geometry cfg vals data 34 0 76 (by decide +kernel)

theorem g35_0 : Slice (root cfg vals data 35) 0 73 :=
  geometry cfg vals data 35 0 73 (by decide +kernel)

theorem g36_0 : Slice (root cfg vals data 36) 0 70 :=
  geometry cfg vals data 36 0 70 (by decide +kernel)

theorem g37_0 : Slice (root cfg vals data 37) 0 67 :=
  geometry cfg vals data 37 0 67 (by decide +kernel)

theorem g38_0 : Slice (root cfg vals data 38) 0 64 :=
  geometry cfg vals data 38 0 64 (by decide +kernel)

theorem g39_0 : Slice (root cfg vals data 39) 0 61 :=
  geometry cfg vals data 39 0 61 (by decide +kernel)

theorem g40_0 : Slice (root cfg vals data 40) 0 58 :=
  geometry cfg vals data 40 0 58 (by decide +kernel)

theorem g41_0 : Slice (root cfg vals data 41) 0 55 :=
  geometry cfg vals data 41 0 55 (by decide +kernel)

theorem g42_0 : Slice (root cfg vals data 42) 0 52 :=
  geometry cfg vals data 42 0 52 (by decide +kernel)

theorem g43_0 : Slice (root cfg vals data 43) 0 49 :=
  geometry cfg vals data 43 0 49 (by decide +kernel)

theorem g44_0 : Slice (root cfg vals data 44) 0 46 :=
  geometry cfg vals data 44 0 46 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
