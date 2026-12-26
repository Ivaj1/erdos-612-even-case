import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g8_50 : Slice (root cfg vals data 8) 50 51 :=
  geometry cfg vals data 8 50 1 (by decide +kernel)

theorem g8_51 : Slice (root cfg vals data 8) 51 52 :=
  geometry cfg vals data 8 51 1 (by decide +kernel)

theorem g8_52 : Slice (root cfg vals data 8) 52 53 :=
  geometry cfg vals data 8 52 1 (by decide +kernel)

theorem g8_53 : Slice (root cfg vals data 8) 53 56 :=
  geometry cfg vals data 8 53 3 (by decide +kernel)

theorem g8_56 : Slice (root cfg vals data 8) 56 59 :=
  geometry cfg vals data 8 56 3 (by decide +kernel)

theorem g8_59 : Slice (root cfg vals data 8) 59 62 :=
  geometry cfg vals data 8 59 3 (by decide +kernel)

theorem g8_62 : Slice (root cfg vals data 8) 62 92 :=
  geometry cfg vals data 8 62 30 (by decide +kernel)

theorem g8_92 : Slice (root cfg vals data 8) 92 154 :=
  geometry cfg vals data 8 92 62 (by decide +kernel)

theorem g9_0 : Slice (root cfg vals data 9) 0 36 :=
  geometry cfg vals data 9 0 36 (by decide +kernel)

theorem g9_36 : Slice (root cfg vals data 9) 36 37 :=
  geometry cfg vals data 9 36 1 (by decide +kernel)

theorem g9_37 : Slice (root cfg vals data 9) 37 38 :=
  geometry cfg vals data 9 37 1 (by decide +kernel)

theorem g9_38 : Slice (root cfg vals data 9) 38 39 :=
  geometry cfg vals data 9 38 1 (by decide +kernel)

end E612.Odd.Weave.T9
