import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

theorem h345 : Slice (row cfg data) 345 348 :=
  horizontal cfg data 345 3 (by decide +kernel)

theorem h348 : Slice (row cfg data) 348 351 :=
  horizontal cfg data 348 3 (by decide +kernel)

theorem h351 : Slice (row cfg data) 351 354 :=
  horizontal cfg data 351 3 (by decide +kernel)

theorem h354 : Slice (row cfg data) 354 357 :=
  horizontal cfg data 354 3 (by decide +kernel)

theorem h357 : Slice (row cfg data) 357 360 :=
  horizontal cfg data 357 3 (by decide +kernel)

end E612.Odd.Weave.T9
