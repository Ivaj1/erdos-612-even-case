import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g12_29 : Slice (root cfg vals data 12) 29 30 :=
  geometry cfg vals data 12 29 1 (by decide +kernel)

theorem g12_30 : Slice (root cfg vals data 12) 30 32 :=
  geometry cfg vals data 12 30 2 (by decide +kernel)

theorem g12_32 : Slice (root cfg vals data 12) 32 35 :=
  geometry cfg vals data 12 32 3 (by decide +kernel)

theorem g12_35 : Slice (root cfg vals data 12) 35 40 :=
  geometry cfg vals data 12 35 5 (by decide +kernel)

theorem g12_40 : Slice (root cfg vals data 12) 40 52 :=
  geometry cfg vals data 12 40 12 (by decide +kernel)

theorem g12_52 : Slice (root cfg vals data 12) 52 142 :=
  geometry cfg vals data 12 52 90 (by decide +kernel)

theorem g13_0 : Slice (root cfg vals data 13) 0 21 :=
  geometry cfg vals data 13 0 21 (by decide +kernel)

theorem g13_21 : Slice (root cfg vals data 13) 21 22 :=
  geometry cfg vals data 13 21 1 (by decide +kernel)

theorem g13_22 : Slice (root cfg vals data 13) 22 23 :=
  geometry cfg vals data 13 22 1 (by decide +kernel)

theorem g13_23 : Slice (root cfg vals data 13) 23 24 :=
  geometry cfg vals data 13 23 1 (by decide +kernel)

end E612.Odd.Weave.T9
