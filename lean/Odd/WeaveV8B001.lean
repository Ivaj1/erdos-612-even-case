import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h8 : Slice (row cfg data) 8 9 :=
  horizontal cfg data 8 1 (by decide +kernel)

theorem h9 : Slice (row cfg data) 9 10 :=
  horizontal cfg data 9 1 (by decide +kernel)

theorem h10 : Slice (row cfg data) 10 11 :=
  horizontal cfg data 10 1 (by decide +kernel)

theorem h11 : Slice (row cfg data) 11 12 :=
  horizontal cfg data 11 1 (by decide +kernel)

theorem h12 : Slice (row cfg data) 12 13 :=
  horizontal cfg data 12 1 (by decide +kernel)

theorem h13 : Slice (row cfg data) 13 14 :=
  horizontal cfg data 13 1 (by decide +kernel)

theorem h14 : Slice (row cfg data) 14 15 :=
  horizontal cfg data 14 1 (by decide +kernel)

theorem h15 : Slice (row cfg data) 15 16 :=
  horizontal cfg data 15 1 (by decide +kernel)

theorem h16 : Slice (row cfg data) 16 17 :=
  horizontal cfg data 16 1 (by decide +kernel)

theorem h17 : Slice (row cfg data) 17 18 :=
  horizontal cfg data 17 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
