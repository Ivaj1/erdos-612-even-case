import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g11_27 : Slice (root cfg vals data 11) 27 29 :=
  geometry cfg vals data 11 27 2 (by decide +kernel)

theorem g11_29 : Slice (root cfg vals data 11) 29 30 :=
  geometry cfg vals data 11 29 1 (by decide +kernel)

theorem g11_30 : Slice (root cfg vals data 11) 30 31 :=
  geometry cfg vals data 11 30 1 (by decide +kernel)

theorem g11_31 : Slice (root cfg vals data 11) 31 32 :=
  geometry cfg vals data 11 31 1 (by decide +kernel)

theorem g11_32 : Slice (root cfg vals data 11) 32 33 :=
  geometry cfg vals data 11 32 1 (by decide +kernel)

theorem g11_33 : Slice (root cfg vals data 11) 33 34 :=
  geometry cfg vals data 11 33 1 (by decide +kernel)

theorem g11_34 : Slice (root cfg vals data 11) 34 35 :=
  geometry cfg vals data 11 34 1 (by decide +kernel)

theorem g11_35 : Slice (root cfg vals data 11) 35 36 :=
  geometry cfg vals data 11 35 1 (by decide +kernel)

theorem g11_36 : Slice (root cfg vals data 11) 36 38 :=
  geometry cfg vals data 11 36 2 (by decide +kernel)

end E612.Odd.Weave.T9
