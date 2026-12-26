import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g9_50 : Slice (root cfg vals data 9) 50 53 :=
  geometry cfg vals data 9 50 3 (by decide +kernel)

theorem g9_53 : Slice (root cfg vals data 9) 53 59 :=
  geometry cfg vals data 9 53 6 (by decide +kernel)

theorem g9_59 : Slice (root cfg vals data 9) 59 85 :=
  geometry cfg vals data 9 59 26 (by decide +kernel)

theorem g9_85 : Slice (root cfg vals data 9) 85 151 :=
  geometry cfg vals data 9 85 66 (by decide +kernel)

theorem g10_0 : Slice (root cfg vals data 10) 0 31 :=
  geometry cfg vals data 10 0 31 (by decide +kernel)

theorem g10_31 : Slice (root cfg vals data 10) 31 33 :=
  geometry cfg vals data 10 31 2 (by decide +kernel)

theorem g10_33 : Slice (root cfg vals data 10) 33 34 :=
  geometry cfg vals data 10 33 1 (by decide +kernel)

theorem g10_34 : Slice (root cfg vals data 10) 34 35 :=
  geometry cfg vals data 10 34 1 (by decide +kernel)

theorem g10_35 : Slice (root cfg vals data 10) 35 36 :=
  geometry cfg vals data 10 35 1 (by decide +kernel)

theorem g10_36 : Slice (root cfg vals data 10) 36 37 :=
  geometry cfg vals data 10 36 1 (by decide +kernel)

theorem g10_37 : Slice (root cfg vals data 10) 37 38 :=
  geometry cfg vals data 10 37 1 (by decide +kernel)

end E612.Odd.Weave.T9
