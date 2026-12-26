import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g24_0 : Slice (root cfg vals data 24) 0 106 :=
  geometry cfg vals data 24 0 106 (by decide +kernel)

theorem g25_0 : Slice (root cfg vals data 25) 0 103 :=
  geometry cfg vals data 25 0 103 (by decide +kernel)

theorem g26_0 : Slice (root cfg vals data 26) 0 100 :=
  geometry cfg vals data 26 0 100 (by decide +kernel)

theorem g27_0 : Slice (root cfg vals data 27) 0 97 :=
  geometry cfg vals data 27 0 97 (by decide +kernel)

theorem g28_0 : Slice (root cfg vals data 28) 0 94 :=
  geometry cfg vals data 28 0 94 (by decide +kernel)

theorem g29_0 : Slice (root cfg vals data 29) 0 91 :=
  geometry cfg vals data 29 0 91 (by decide +kernel)

theorem g30_0 : Slice (root cfg vals data 30) 0 88 :=
  geometry cfg vals data 30 0 88 (by decide +kernel)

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

end E612.Odd.Weave.T9
