import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_158 : Slice (root cfg vals data 1) 158 161 :=
  geometry cfg vals data 1 158 3 (by decide +kernel)

theorem g1_161 : Slice (root cfg vals data 1) 161 172 :=
  geometry cfg vals data 1 161 11 (by decide +kernel)

theorem g1_172 : Slice (root cfg vals data 1) 172 175 :=
  geometry cfg vals data 1 172 3 (by decide +kernel)

theorem g2_0 : Slice (root cfg vals data 2) 0 75 :=
  geometry cfg vals data 2 0 75 (by decide +kernel)

theorem g2_75 : Slice (root cfg vals data 2) 75 81 :=
  geometry cfg vals data 2 75 6 (by decide +kernel)

theorem g2_81 : Slice (root cfg vals data 2) 81 85 :=
  geometry cfg vals data 2 81 4 (by decide +kernel)

theorem g2_85 : Slice (root cfg vals data 2) 85 89 :=
  geometry cfg vals data 2 85 4 (by decide +kernel)

theorem g2_89 : Slice (root cfg vals data 2) 89 91 :=
  geometry cfg vals data 2 89 2 (by decide +kernel)

theorem g2_91 : Slice (root cfg vals data 2) 91 93 :=
  geometry cfg vals data 2 91 2 (by decide +kernel)

theorem g2_93 : Slice (root cfg vals data 2) 93 95 :=
  geometry cfg vals data 2 93 2 (by decide +kernel)

theorem g2_95 : Slice (root cfg vals data 2) 95 96 :=
  geometry cfg vals data 2 95 1 (by decide +kernel)

theorem g2_96 : Slice (root cfg vals data 2) 96 97 :=
  geometry cfg vals data 2 96 1 (by decide +kernel)

end E612.Odd.Weave.T9
