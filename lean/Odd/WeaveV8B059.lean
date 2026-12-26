import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2321 : Slice (row cfg data) 2321 2330 :=
  horizontal cfg data 2321 9 (by decide +kernel)

theorem h2330 : Slice (row cfg data) 2330 2341 :=
  horizontal cfg data 2330 11 (by decide +kernel)

theorem h2341 : Slice (row cfg data) 2341 2354 :=
  horizontal cfg data 2341 13 (by decide +kernel)

theorem h2354 : Slice (row cfg data) 2354 2370 :=
  horizontal cfg data 2354 16 (by decide +kernel)

theorem h2370 : Slice (row cfg data) 2370 2390 :=
  horizontal cfg data 2370 20 (by decide +kernel)

theorem h2390 : Slice (row cfg data) 2390 2413 :=
  horizontal cfg data 2390 23 (by decide +kernel)

theorem h2413 : Slice (row cfg data) 2413 2440 :=
  horizontal cfg data 2413 27 (by decide +kernel)

theorem h2440 : Slice (row cfg data) 2440 2486 :=
  horizontal cfg data 2440 46 (by decide +kernel)

theorem h2486 : Slice (row cfg data) 2486 2538 :=
  horizontal cfg data 2486 52 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
