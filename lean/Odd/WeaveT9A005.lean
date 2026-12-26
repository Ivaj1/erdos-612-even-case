import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_88 : Slice (root cfg vals data 1) 88 103 :=
  geometry cfg vals data 1 88 15 (by decide +kernel)

theorem g1_103 : Slice (root cfg vals data 1) 103 110 :=
  geometry cfg vals data 1 103 7 (by decide +kernel)

theorem g1_110 : Slice (root cfg vals data 1) 110 112 :=
  geometry cfg vals data 1 110 2 (by decide +kernel)

theorem g1_112 : Slice (root cfg vals data 1) 112 113 :=
  geometry cfg vals data 1 112 1 (by decide +kernel)

theorem g1_113 : Slice (root cfg vals data 1) 113 114 :=
  geometry cfg vals data 1 113 1 (by decide +kernel)

theorem g1_114 : Slice (root cfg vals data 1) 114 115 :=
  geometry cfg vals data 1 114 1 (by decide +kernel)

theorem g1_115 : Slice (root cfg vals data 1) 115 116 :=
  geometry cfg vals data 1 115 1 (by decide +kernel)

theorem g1_116 : Slice (root cfg vals data 1) 116 117 :=
  geometry cfg vals data 1 116 1 (by decide +kernel)

theorem g1_117 : Slice (root cfg vals data 1) 117 118 :=
  geometry cfg vals data 1 117 1 (by decide +kernel)

theorem g1_118 : Slice (root cfg vals data 1) 118 119 :=
  geometry cfg vals data 1 118 1 (by decide +kernel)

end E612.Odd.Weave.T9
