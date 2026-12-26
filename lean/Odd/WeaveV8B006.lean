import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h77 : Slice (row cfg data) 77 78 :=
  horizontal cfg data 77 1 (by decide +kernel)

theorem h78 : Slice (row cfg data) 78 79 :=
  horizontal cfg data 78 1 (by decide +kernel)

theorem h79 : Slice (row cfg data) 79 80 :=
  horizontal cfg data 79 1 (by decide +kernel)

theorem h80 : Slice (row cfg data) 80 81 :=
  horizontal cfg data 80 1 (by decide +kernel)

theorem h81 : Slice (row cfg data) 81 82 :=
  horizontal cfg data 81 1 (by decide +kernel)

theorem h82 : Slice (row cfg data) 82 83 :=
  horizontal cfg data 82 1 (by decide +kernel)

theorem h83 : Slice (row cfg data) 83 84 :=
  horizontal cfg data 83 1 (by decide +kernel)

theorem h84 : Slice (row cfg data) 84 85 :=
  horizontal cfg data 84 1 (by decide +kernel)

theorem h85 : Slice (row cfg data) 85 86 :=
  horizontal cfg data 85 1 (by decide +kernel)

theorem h86 : Slice (row cfg data) 86 87 :=
  horizontal cfg data 86 1 (by decide +kernel)

theorem h87 : Slice (row cfg data) 87 88 :=
  horizontal cfg data 87 1 (by decide +kernel)

theorem h88 : Slice (row cfg data) 88 89 :=
  horizontal cfg data 88 1 (by decide +kernel)

theorem h89 : Slice (row cfg data) 89 90 :=
  horizontal cfg data 89 1 (by decide +kernel)

theorem h90 : Slice (row cfg data) 90 91 :=
  horizontal cfg data 90 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
