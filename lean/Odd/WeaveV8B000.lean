import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h0 : Slice (row cfg data) 0 1 :=
  horizontal cfg data 0 1 (by decide +kernel)

theorem h1 : Slice (row cfg data) 1 2 :=
  horizontal cfg data 1 1 (by decide +kernel)

theorem h2 : Slice (row cfg data) 2 3 :=
  horizontal cfg data 2 1 (by decide +kernel)

theorem h3 : Slice (row cfg data) 3 4 :=
  horizontal cfg data 3 1 (by decide +kernel)

theorem h4 : Slice (row cfg data) 4 5 :=
  horizontal cfg data 4 1 (by decide +kernel)

theorem h5 : Slice (row cfg data) 5 6 :=
  horizontal cfg data 5 1 (by decide +kernel)

theorem h6 : Slice (row cfg data) 6 7 :=
  horizontal cfg data 6 1 (by decide +kernel)

theorem h7 : Slice (row cfg data) 7 8 :=
  horizontal cfg data 7 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
