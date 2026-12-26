import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

theorem h360 : Slice (row cfg data) 360 363 :=
  horizontal cfg data 360 3 (by decide +kernel)

theorem h363 : Slice (row cfg data) 363 366 :=
  horizontal cfg data 363 3 (by decide +kernel)

theorem h366 : Slice (row cfg data) 366 369 :=
  horizontal cfg data 366 3 (by decide +kernel)

theorem h369 : Slice (row cfg data) 369 372 :=
  horizontal cfg data 369 3 (by decide +kernel)

theorem h372 : Slice (row cfg data) 372 375 :=
  horizontal cfg data 372 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
