import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_0 : Slice (root cfg vals data 0) 0 82 :=
  geometry cfg vals data 0 0 82 (by decide +kernel)

theorem g0_82 : Slice (root cfg vals data 0) 82 88 :=
  geometry cfg vals data 0 82 6 (by decide +kernel)

theorem g0_88 : Slice (root cfg vals data 0) 88 89 :=
  geometry cfg vals data 0 88 1 (by decide +kernel)

theorem g0_89 : Slice (root cfg vals data 0) 89 90 :=
  geometry cfg vals data 0 89 1 (by decide +kernel)

theorem g0_90 : Slice (root cfg vals data 0) 90 91 :=
  geometry cfg vals data 0 90 1 (by decide +kernel)

theorem g0_91 : Slice (root cfg vals data 0) 91 92 :=
  geometry cfg vals data 0 91 1 (by decide +kernel)

theorem g0_92 : Slice (root cfg vals data 0) 92 93 :=
  geometry cfg vals data 0 92 1 (by decide +kernel)

theorem g0_93 : Slice (root cfg vals data 0) 93 94 :=
  geometry cfg vals data 0 93 1 (by decide +kernel)

theorem g0_94 : Slice (root cfg vals data 0) 94 95 :=
  geometry cfg vals data 0 94 1 (by decide +kernel)

theorem g0_95 : Slice (root cfg vals data 0) 95 96 :=
  geometry cfg vals data 0 95 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
