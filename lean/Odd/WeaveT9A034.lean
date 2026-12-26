import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g10_38 : Slice (root cfg vals data 10) 38 39 :=
  geometry cfg vals data 10 38 1 (by decide +kernel)

theorem g10_39 : Slice (root cfg vals data 10) 39 40 :=
  geometry cfg vals data 10 39 1 (by decide +kernel)

theorem g10_40 : Slice (root cfg vals data 10) 40 41 :=
  geometry cfg vals data 10 40 1 (by decide +kernel)

theorem g10_41 : Slice (root cfg vals data 10) 41 42 :=
  geometry cfg vals data 10 41 1 (by decide +kernel)

theorem g10_42 : Slice (root cfg vals data 10) 42 44 :=
  geometry cfg vals data 10 42 2 (by decide +kernel)

theorem g10_44 : Slice (root cfg vals data 10) 44 47 :=
  geometry cfg vals data 10 44 3 (by decide +kernel)

theorem g10_47 : Slice (root cfg vals data 10) 47 54 :=
  geometry cfg vals data 10 47 7 (by decide +kernel)

theorem g10_54 : Slice (root cfg vals data 10) 54 138 :=
  geometry cfg vals data 10 54 84 (by decide +kernel)

theorem g10_138 : Slice (root cfg vals data 10) 138 148 :=
  geometry cfg vals data 10 138 10 (by decide +kernel)

theorem g11_0 : Slice (root cfg vals data 11) 0 27 :=
  geometry cfg vals data 11 0 27 (by decide +kernel)

end E612.Odd.Weave.T9
