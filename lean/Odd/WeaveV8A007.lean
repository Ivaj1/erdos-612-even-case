import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_89 : Slice (root cfg vals data 1) 89 90 :=
  geometry cfg vals data 1 89 1 (by decide +kernel)

theorem g1_90 : Slice (root cfg vals data 1) 90 91 :=
  geometry cfg vals data 1 90 1 (by decide +kernel)

theorem g1_91 : Slice (root cfg vals data 1) 91 92 :=
  geometry cfg vals data 1 91 1 (by decide +kernel)

theorem g1_92 : Slice (root cfg vals data 1) 92 93 :=
  geometry cfg vals data 1 92 1 (by decide +kernel)

theorem g1_93 : Slice (root cfg vals data 1) 93 94 :=
  geometry cfg vals data 1 93 1 (by decide +kernel)

theorem g1_94 : Slice (root cfg vals data 1) 94 95 :=
  geometry cfg vals data 1 94 1 (by decide +kernel)

theorem g1_95 : Slice (root cfg vals data 1) 95 97 :=
  geometry cfg vals data 1 95 2 (by decide +kernel)

theorem g1_97 : Slice (root cfg vals data 1) 97 99 :=
  geometry cfg vals data 1 97 2 (by decide +kernel)

theorem g1_99 : Slice (root cfg vals data 1) 99 100 :=
  geometry cfg vals data 1 99 1 (by decide +kernel)

theorem g1_100 : Slice (root cfg vals data 1) 100 101 :=
  geometry cfg vals data 1 100 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
