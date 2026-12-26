import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_73 : Slice (root cfg vals data 4) 73 74 :=
  geometry cfg vals data 4 73 1 (by decide +kernel)

theorem g4_74 : Slice (root cfg vals data 4) 74 75 :=
  geometry cfg vals data 4 74 1 (by decide +kernel)

theorem g4_75 : Slice (root cfg vals data 4) 75 76 :=
  geometry cfg vals data 4 75 1 (by decide +kernel)

theorem g4_76 : Slice (root cfg vals data 4) 76 77 :=
  geometry cfg vals data 4 76 1 (by decide +kernel)

theorem g4_77 : Slice (root cfg vals data 4) 77 78 :=
  geometry cfg vals data 4 77 1 (by decide +kernel)

theorem g4_78 : Slice (root cfg vals data 4) 78 79 :=
  geometry cfg vals data 4 78 1 (by decide +kernel)

theorem g4_79 : Slice (root cfg vals data 4) 79 80 :=
  geometry cfg vals data 4 79 1 (by decide +kernel)

theorem g4_80 : Slice (root cfg vals data 4) 80 81 :=
  geometry cfg vals data 4 80 1 (by decide +kernel)

theorem g4_81 : Slice (root cfg vals data 4) 81 82 :=
  geometry cfg vals data 4 81 1 (by decide +kernel)

end E612.Odd.Weave.T9
