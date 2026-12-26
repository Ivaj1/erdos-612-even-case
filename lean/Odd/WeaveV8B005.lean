import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h63 : Slice (row cfg data) 63 64 :=
  horizontal cfg data 63 1 (by decide +kernel)

theorem h64 : Slice (row cfg data) 64 65 :=
  horizontal cfg data 64 1 (by decide +kernel)

theorem h65 : Slice (row cfg data) 65 66 :=
  horizontal cfg data 65 1 (by decide +kernel)

theorem h66 : Slice (row cfg data) 66 67 :=
  horizontal cfg data 66 1 (by decide +kernel)

theorem h67 : Slice (row cfg data) 67 68 :=
  horizontal cfg data 67 1 (by decide +kernel)

theorem h68 : Slice (row cfg data) 68 69 :=
  horizontal cfg data 68 1 (by decide +kernel)

theorem h69 : Slice (row cfg data) 69 70 :=
  horizontal cfg data 69 1 (by decide +kernel)

theorem h70 : Slice (row cfg data) 70 71 :=
  horizontal cfg data 70 1 (by decide +kernel)

theorem h71 : Slice (row cfg data) 71 72 :=
  horizontal cfg data 71 1 (by decide +kernel)

theorem h72 : Slice (row cfg data) 72 73 :=
  horizontal cfg data 72 1 (by decide +kernel)

theorem h73 : Slice (row cfg data) 73 74 :=
  horizontal cfg data 73 1 (by decide +kernel)

theorem h74 : Slice (row cfg data) 74 75 :=
  horizontal cfg data 74 1 (by decide +kernel)

theorem h75 : Slice (row cfg data) 75 76 :=
  horizontal cfg data 75 1 (by decide +kernel)

theorem h76 : Slice (row cfg data) 76 77 :=
  horizontal cfg data 76 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
