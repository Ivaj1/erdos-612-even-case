import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h121 : Slice (row cfg data) 121 122 :=
  horizontal cfg data 121 1 (by decide +kernel)

theorem h122 : Slice (row cfg data) 122 123 :=
  horizontal cfg data 122 1 (by decide +kernel)

theorem h123 : Slice (row cfg data) 123 124 :=
  horizontal cfg data 123 1 (by decide +kernel)

theorem h124 : Slice (row cfg data) 124 125 :=
  horizontal cfg data 124 1 (by decide +kernel)

theorem h125 : Slice (row cfg data) 125 126 :=
  horizontal cfg data 125 1 (by decide +kernel)

theorem h126 : Slice (row cfg data) 126 127 :=
  horizontal cfg data 126 1 (by decide +kernel)

theorem h127 : Slice (row cfg data) 127 128 :=
  horizontal cfg data 127 1 (by decide +kernel)

theorem h128 : Slice (row cfg data) 128 129 :=
  horizontal cfg data 128 1 (by decide +kernel)

theorem h129 : Slice (row cfg data) 129 130 :=
  horizontal cfg data 129 1 (by decide +kernel)

theorem h130 : Slice (row cfg data) 130 131 :=
  horizontal cfg data 130 1 (by decide +kernel)

theorem h131 : Slice (row cfg data) 131 132 :=
  horizontal cfg data 131 1 (by decide +kernel)

theorem h132 : Slice (row cfg data) 132 133 :=
  horizontal cfg data 132 1 (by decide +kernel)

theorem h133 : Slice (row cfg data) 133 135 :=
  horizontal cfg data 133 2 (by decide +kernel)

theorem h135 : Slice (row cfg data) 135 137 :=
  horizontal cfg data 135 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
