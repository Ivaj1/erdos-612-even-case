import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g9_39 : Slice (root cfg vals data 9) 39 40 :=
  geometry cfg vals data 9 39 1 (by decide +kernel)

theorem g9_40 : Slice (root cfg vals data 9) 40 41 :=
  geometry cfg vals data 9 40 1 (by decide +kernel)

theorem g9_41 : Slice (root cfg vals data 9) 41 42 :=
  geometry cfg vals data 9 41 1 (by decide +kernel)

theorem g9_42 : Slice (root cfg vals data 9) 42 43 :=
  geometry cfg vals data 9 42 1 (by decide +kernel)

theorem g9_43 : Slice (root cfg vals data 9) 43 44 :=
  geometry cfg vals data 9 43 1 (by decide +kernel)

theorem g9_44 : Slice (root cfg vals data 9) 44 45 :=
  geometry cfg vals data 9 44 1 (by decide +kernel)

theorem g9_45 : Slice (root cfg vals data 9) 45 46 :=
  geometry cfg vals data 9 45 1 (by decide +kernel)

theorem g9_46 : Slice (root cfg vals data 9) 46 47 :=
  geometry cfg vals data 9 46 1 (by decide +kernel)

theorem g9_47 : Slice (root cfg vals data 9) 47 50 :=
  geometry cfg vals data 9 47 3 (by decide +kernel)

end E612.Odd.Weave.T9
