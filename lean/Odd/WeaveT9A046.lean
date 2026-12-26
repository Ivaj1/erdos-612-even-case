import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

end E612.Odd.Weave.T9
