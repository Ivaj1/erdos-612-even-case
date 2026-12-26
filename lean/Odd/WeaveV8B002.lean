import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h18 : Slice (row cfg data) 18 19 :=
  horizontal cfg data 18 1 (by decide +kernel)

theorem h19 : Slice (row cfg data) 19 20 :=
  horizontal cfg data 19 1 (by decide +kernel)

theorem h20 : Slice (row cfg data) 20 21 :=
  horizontal cfg data 20 1 (by decide +kernel)

theorem h21 : Slice (row cfg data) 21 22 :=
  horizontal cfg data 21 1 (by decide +kernel)

theorem h22 : Slice (row cfg data) 22 23 :=
  horizontal cfg data 22 1 (by decide +kernel)

theorem h23 : Slice (row cfg data) 23 24 :=
  horizontal cfg data 23 1 (by decide +kernel)

theorem h24 : Slice (row cfg data) 24 25 :=
  horizontal cfg data 24 1 (by decide +kernel)

theorem h25 : Slice (row cfg data) 25 26 :=
  horizontal cfg data 25 1 (by decide +kernel)

theorem h26 : Slice (row cfg data) 26 27 :=
  horizontal cfg data 26 1 (by decide +kernel)

theorem h27 : Slice (row cfg data) 27 28 :=
  horizontal cfg data 27 1 (by decide +kernel)

theorem h28 : Slice (row cfg data) 28 29 :=
  horizontal cfg data 28 1 (by decide +kernel)

theorem h29 : Slice (row cfg data) 29 30 :=
  horizontal cfg data 29 1 (by decide +kernel)

theorem h30 : Slice (row cfg data) 30 31 :=
  horizontal cfg data 30 1 (by decide +kernel)

theorem h31 : Slice (row cfg data) 31 32 :=
  horizontal cfg data 31 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
