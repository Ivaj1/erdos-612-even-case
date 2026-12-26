import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h315 : Slice (row cfg data) 315 318 :=
  horizontal cfg data 315 3 (by decide +kernel)

theorem h318 : Slice (row cfg data) 318 321 :=
  horizontal cfg data 318 3 (by decide +kernel)

theorem h321 : Slice (row cfg data) 321 324 :=
  horizontal cfg data 321 3 (by decide +kernel)

theorem h324 : Slice (row cfg data) 324 327 :=
  horizontal cfg data 324 3 (by decide +kernel)

theorem h327 : Slice (row cfg data) 327 330 :=
  horizontal cfg data 327 3 (by decide +kernel)

theorem h330 : Slice (row cfg data) 330 333 :=
  horizontal cfg data 330 3 (by decide +kernel)

theorem h333 : Slice (row cfg data) 333 336 :=
  horizontal cfg data 333 3 (by decide +kernel)

theorem h336 : Slice (row cfg data) 336 339 :=
  horizontal cfg data 336 3 (by decide +kernel)

theorem h339 : Slice (row cfg data) 339 342 :=
  horizontal cfg data 339 3 (by decide +kernel)

theorem h342 : Slice (row cfg data) 342 345 :=
  horizontal cfg data 342 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
