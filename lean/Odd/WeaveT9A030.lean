import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g7_126 : Slice (root cfg vals data 7) 126 157 :=
  geometry cfg vals data 7 126 31 (by decide +kernel)

theorem g8_0 : Slice (root cfg vals data 8) 0 41 :=
  geometry cfg vals data 8 0 41 (by decide +kernel)

theorem g8_41 : Slice (root cfg vals data 8) 41 43 :=
  geometry cfg vals data 8 41 2 (by decide +kernel)

theorem g8_43 : Slice (root cfg vals data 8) 43 44 :=
  geometry cfg vals data 8 43 1 (by decide +kernel)

theorem g8_44 : Slice (root cfg vals data 8) 44 45 :=
  geometry cfg vals data 8 44 1 (by decide +kernel)

theorem g8_45 : Slice (root cfg vals data 8) 45 46 :=
  geometry cfg vals data 8 45 1 (by decide +kernel)

theorem g8_46 : Slice (root cfg vals data 8) 46 47 :=
  geometry cfg vals data 8 46 1 (by decide +kernel)

theorem g8_47 : Slice (root cfg vals data 8) 47 48 :=
  geometry cfg vals data 8 47 1 (by decide +kernel)

theorem g8_48 : Slice (root cfg vals data 8) 48 49 :=
  geometry cfg vals data 8 48 1 (by decide +kernel)

theorem g8_49 : Slice (root cfg vals data 8) 49 50 :=
  geometry cfg vals data 8 49 1 (by decide +kernel)

end E612.Odd.Weave.T9
