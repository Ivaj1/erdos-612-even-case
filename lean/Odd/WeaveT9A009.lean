import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_144 : Slice (root cfg vals data 1) 144 145 :=
  geometry cfg vals data 1 144 1 (by decide +kernel)

theorem g1_145 : Slice (root cfg vals data 1) 145 146 :=
  geometry cfg vals data 1 145 1 (by decide +kernel)

theorem g1_146 : Slice (root cfg vals data 1) 146 147 :=
  geometry cfg vals data 1 146 1 (by decide +kernel)

theorem g1_147 : Slice (root cfg vals data 1) 147 148 :=
  geometry cfg vals data 1 147 1 (by decide +kernel)

theorem g1_148 : Slice (root cfg vals data 1) 148 149 :=
  geometry cfg vals data 1 148 1 (by decide +kernel)

theorem g1_149 : Slice (root cfg vals data 1) 149 150 :=
  geometry cfg vals data 1 149 1 (by decide +kernel)

theorem g1_150 : Slice (root cfg vals data 1) 150 151 :=
  geometry cfg vals data 1 150 1 (by decide +kernel)

theorem g1_151 : Slice (root cfg vals data 1) 151 152 :=
  geometry cfg vals data 1 151 1 (by decide +kernel)

theorem g1_152 : Slice (root cfg vals data 1) 152 153 :=
  geometry cfg vals data 1 152 1 (by decide +kernel)

theorem g1_153 : Slice (root cfg vals data 1) 153 155 :=
  geometry cfg vals data 1 153 2 (by decide +kernel)

theorem g1_155 : Slice (root cfg vals data 1) 155 158 :=
  geometry cfg vals data 1 155 3 (by decide +kernel)

end E612.Odd.Weave.T9
