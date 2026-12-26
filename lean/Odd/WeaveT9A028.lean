import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g6_147 : Slice (root cfg vals data 6) 147 159 :=
  geometry cfg vals data 6 147 12 (by decide +kernel)

theorem g6_159 : Slice (root cfg vals data 6) 159 160 :=
  geometry cfg vals data 6 159 1 (by decide +kernel)

theorem g7_0 : Slice (root cfg vals data 7) 0 45 :=
  geometry cfg vals data 7 0 45 (by decide +kernel)

theorem g7_45 : Slice (root cfg vals data 7) 45 47 :=
  geometry cfg vals data 7 45 2 (by decide +kernel)

theorem g7_47 : Slice (root cfg vals data 7) 47 48 :=
  geometry cfg vals data 7 47 1 (by decide +kernel)

theorem g7_48 : Slice (root cfg vals data 7) 48 49 :=
  geometry cfg vals data 7 48 1 (by decide +kernel)

theorem g7_49 : Slice (root cfg vals data 7) 49 50 :=
  geometry cfg vals data 7 49 1 (by decide +kernel)

theorem g7_50 : Slice (root cfg vals data 7) 50 51 :=
  geometry cfg vals data 7 50 1 (by decide +kernel)

theorem g7_51 : Slice (root cfg vals data 7) 51 52 :=
  geometry cfg vals data 7 51 1 (by decide +kernel)

theorem g7_52 : Slice (root cfg vals data 7) 52 53 :=
  geometry cfg vals data 7 52 1 (by decide +kernel)

theorem g7_53 : Slice (root cfg vals data 7) 53 54 :=
  geometry cfg vals data 7 53 1 (by decide +kernel)

end E612.Odd.Weave.T9
