import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g13_24 : Slice (root cfg vals data 13) 24 25 :=
  geometry cfg vals data 13 24 1 (by decide +kernel)

theorem g13_25 : Slice (root cfg vals data 13) 25 27 :=
  geometry cfg vals data 13 25 2 (by decide +kernel)

theorem g13_27 : Slice (root cfg vals data 13) 27 32 :=
  geometry cfg vals data 13 27 5 (by decide +kernel)

theorem g13_32 : Slice (root cfg vals data 13) 32 48 :=
  geometry cfg vals data 13 32 16 (by decide +kernel)

theorem g13_48 : Slice (root cfg vals data 13) 48 139 :=
  geometry cfg vals data 13 48 91 (by decide +kernel)

theorem g14_0 : Slice (root cfg vals data 14) 0 17 :=
  geometry cfg vals data 14 0 17 (by decide +kernel)

theorem g14_17 : Slice (root cfg vals data 14) 17 18 :=
  geometry cfg vals data 14 17 1 (by decide +kernel)

theorem g14_18 : Slice (root cfg vals data 14) 18 19 :=
  geometry cfg vals data 14 18 1 (by decide +kernel)

theorem g14_19 : Slice (root cfg vals data 14) 19 20 :=
  geometry cfg vals data 14 19 1 (by decide +kernel)

theorem g14_20 : Slice (root cfg vals data 14) 20 22 :=
  geometry cfg vals data 14 20 2 (by decide +kernel)

end E612.Odd.Weave.T9
