import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h131 : Slice (row cfg data) 131 133 :=
  horizontal cfg data 131 2 (by decide +kernel)

theorem lower131 : Slice (lower data) 131 133 :=
  high data 131 2 (by decide +kernel)

theorem h133 : Slice (row cfg data) 133 135 :=
  horizontal cfg data 133 2 (by decide +kernel)

theorem lower133 : Slice (lower data) 133 135 :=
  high data 133 2 (by decide +kernel)

theorem h135 : Slice (row cfg data) 135 137 :=
  horizontal cfg data 135 2 (by decide +kernel)

theorem lower135 : Slice (lower data) 135 137 :=
  high data 135 2 (by decide +kernel)

theorem h137 : Slice (row cfg data) 137 139 :=
  horizontal cfg data 137 2 (by decide +kernel)

theorem lower137 : Slice (lower data) 137 139 :=
  high data 137 2 (by decide +kernel)

theorem h139 : Slice (row cfg data) 139 141 :=
  horizontal cfg data 139 2 (by decide +kernel)

theorem lower139 : Slice (lower data) 139 141 :=
  high data 139 2 (by decide +kernel)

theorem h141 : Slice (row cfg data) 141 143 :=
  horizontal cfg data 141 2 (by decide +kernel)

theorem lower141 : Slice (lower data) 141 143 :=
  high data 141 2 (by decide +kernel)

theorem h143 : Slice (row cfg data) 143 145 :=
  horizontal cfg data 143 2 (by decide +kernel)

theorem lower143 : Slice (lower data) 143 145 :=
  high data 143 2 (by decide +kernel)

theorem h145 : Slice (row cfg data) 145 147 :=
  horizontal cfg data 145 2 (by decide +kernel)

theorem lower145 : Slice (lower data) 145 147 :=
  high data 145 2 (by decide +kernel)

theorem h147 : Slice (row cfg data) 147 149 :=
  horizontal cfg data 147 2 (by decide +kernel)

theorem lower147 : Slice (lower data) 147 149 :=
  high data 147 2 (by decide +kernel)

theorem h149 : Slice (row cfg data) 149 151 :=
  horizontal cfg data 149 2 (by decide +kernel)

theorem lower149 : Slice (lower data) 149 151 :=
  high data 149 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
