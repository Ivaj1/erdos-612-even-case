import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h137 : Slice (row cfg data) 137 139 :=
  horizontal cfg data 137 2 (by decide +kernel)

theorem h139 : Slice (row cfg data) 139 141 :=
  horizontal cfg data 139 2 (by decide +kernel)

theorem h141 : Slice (row cfg data) 141 143 :=
  horizontal cfg data 141 2 (by decide +kernel)

theorem h143 : Slice (row cfg data) 143 145 :=
  horizontal cfg data 143 2 (by decide +kernel)

theorem h145 : Slice (row cfg data) 145 147 :=
  horizontal cfg data 145 2 (by decide +kernel)

theorem h147 : Slice (row cfg data) 147 149 :=
  horizontal cfg data 147 2 (by decide +kernel)

theorem h149 : Slice (row cfg data) 149 151 :=
  horizontal cfg data 149 2 (by decide +kernel)

theorem h151 : Slice (row cfg data) 151 153 :=
  horizontal cfg data 151 2 (by decide +kernel)

theorem h153 : Slice (row cfg data) 153 155 :=
  horizontal cfg data 153 2 (by decide +kernel)

theorem h155 : Slice (row cfg data) 155 157 :=
  horizontal cfg data 155 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
