import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h91 : Slice (row cfg data) 91 92 :=
  horizontal cfg data 91 1 (by decide +kernel)

theorem h92 : Slice (row cfg data) 92 93 :=
  horizontal cfg data 92 1 (by decide +kernel)

theorem h93 : Slice (row cfg data) 93 94 :=
  horizontal cfg data 93 1 (by decide +kernel)

theorem h94 : Slice (row cfg data) 94 95 :=
  horizontal cfg data 94 1 (by decide +kernel)

theorem h95 : Slice (row cfg data) 95 96 :=
  horizontal cfg data 95 1 (by decide +kernel)

theorem h96 : Slice (row cfg data) 96 97 :=
  horizontal cfg data 96 1 (by decide +kernel)

theorem h97 : Slice (row cfg data) 97 98 :=
  horizontal cfg data 97 1 (by decide +kernel)

theorem h98 : Slice (row cfg data) 98 99 :=
  horizontal cfg data 98 1 (by decide +kernel)

theorem h99 : Slice (row cfg data) 99 100 :=
  horizontal cfg data 99 1 (by decide +kernel)

theorem h100 : Slice (row cfg data) 100 101 :=
  horizontal cfg data 100 1 (by decide +kernel)

theorem h101 : Slice (row cfg data) 101 102 :=
  horizontal cfg data 101 1 (by decide +kernel)

theorem h102 : Slice (row cfg data) 102 103 :=
  horizontal cfg data 102 1 (by decide +kernel)

theorem h103 : Slice (row cfg data) 103 104 :=
  horizontal cfg data 103 1 (by decide +kernel)

theorem h104 : Slice (row cfg data) 104 105 :=
  horizontal cfg data 104 1 (by decide +kernel)

theorem h105 : Slice (row cfg data) 105 106 :=
  horizontal cfg data 105 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
