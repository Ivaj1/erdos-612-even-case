import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g11_38 : Slice (root cfg vals data 11) 38 41 :=
  geometry cfg vals data 11 38 3 (by decide +kernel)

theorem g11_41 : Slice (root cfg vals data 11) 41 44 :=
  geometry cfg vals data 11 41 3 (by decide +kernel)

theorem g11_44 : Slice (root cfg vals data 11) 44 56 :=
  geometry cfg vals data 11 44 12 (by decide +kernel)

theorem g11_56 : Slice (root cfg vals data 11) 56 145 :=
  geometry cfg vals data 11 56 89 (by decide +kernel)

theorem g12_0 : Slice (root cfg vals data 12) 0 23 :=
  geometry cfg vals data 12 0 23 (by decide +kernel)

theorem g12_23 : Slice (root cfg vals data 12) 23 25 :=
  geometry cfg vals data 12 23 2 (by decide +kernel)

theorem g12_25 : Slice (root cfg vals data 12) 25 26 :=
  geometry cfg vals data 12 25 1 (by decide +kernel)

theorem g12_26 : Slice (root cfg vals data 12) 26 27 :=
  geometry cfg vals data 12 26 1 (by decide +kernel)

theorem g12_27 : Slice (root cfg vals data 12) 27 28 :=
  geometry cfg vals data 12 27 1 (by decide +kernel)

theorem g12_28 : Slice (root cfg vals data 12) 28 29 :=
  geometry cfg vals data 12 28 1 (by decide +kernel)

end E612.Odd.Weave.T9
