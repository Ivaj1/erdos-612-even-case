import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g4_82 : Slice (root cfg vals data 4) 82 83 :=
  geometry cfg vals data 4 82 1 (by decide +kernel)

theorem g4_83 : Slice (root cfg vals data 4) 83 85 :=
  geometry cfg vals data 4 83 2 (by decide +kernel)

theorem g4_85 : Slice (root cfg vals data 4) 85 87 :=
  geometry cfg vals data 4 85 2 (by decide +kernel)

theorem g4_87 : Slice (root cfg vals data 4) 87 90 :=
  geometry cfg vals data 4 87 3 (by decide +kernel)

theorem g4_90 : Slice (root cfg vals data 4) 90 93 :=
  geometry cfg vals data 4 90 3 (by decide +kernel)

theorem g4_93 : Slice (root cfg vals data 4) 93 96 :=
  geometry cfg vals data 4 93 3 (by decide +kernel)

theorem g4_96 : Slice (root cfg vals data 4) 96 99 :=
  geometry cfg vals data 4 96 3 (by decide +kernel)

theorem g4_99 : Slice (root cfg vals data 4) 99 102 :=
  geometry cfg vals data 4 99 3 (by decide +kernel)

theorem g4_102 : Slice (root cfg vals data 4) 102 110 :=
  geometry cfg vals data 4 102 8 (by decide +kernel)

theorem g4_110 : Slice (root cfg vals data 4) 110 126 :=
  geometry cfg vals data 4 110 16 (by decide +kernel)

theorem g4_126 : Slice (root cfg vals data 4) 126 140 :=
  geometry cfg vals data 4 126 14 (by decide +kernel)

end E612.Odd.Weave.T9
