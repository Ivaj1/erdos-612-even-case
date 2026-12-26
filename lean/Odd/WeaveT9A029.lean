import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g7_54 : Slice (root cfg vals data 7) 54 55 :=
  geometry cfg vals data 7 54 1 (by decide +kernel)

theorem g7_55 : Slice (root cfg vals data 7) 55 56 :=
  geometry cfg vals data 7 55 1 (by decide +kernel)

theorem g7_56 : Slice (root cfg vals data 7) 56 57 :=
  geometry cfg vals data 7 56 1 (by decide +kernel)

theorem g7_57 : Slice (root cfg vals data 7) 57 58 :=
  geometry cfg vals data 7 57 1 (by decide +kernel)

theorem g7_58 : Slice (root cfg vals data 7) 58 59 :=
  geometry cfg vals data 7 58 1 (by decide +kernel)

theorem g7_59 : Slice (root cfg vals data 7) 59 62 :=
  geometry cfg vals data 7 59 3 (by decide +kernel)

theorem g7_62 : Slice (root cfg vals data 7) 62 65 :=
  geometry cfg vals data 7 62 3 (by decide +kernel)

theorem g7_65 : Slice (root cfg vals data 7) 65 73 :=
  geometry cfg vals data 7 65 8 (by decide +kernel)

theorem g7_73 : Slice (root cfg vals data 7) 73 126 :=
  geometry cfg vals data 7 73 53 (by decide +kernel)

end E612.Odd.Weave.T9
