import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h375 : Slice (row cfg data) 375 378 :=
  horizontal cfg data 375 3 (by decide +kernel)

theorem h378 : Slice (row cfg data) 378 381 :=
  horizontal cfg data 378 3 (by decide +kernel)

theorem h381 : Slice (row cfg data) 381 384 :=
  horizontal cfg data 381 3 (by decide +kernel)

theorem h384 : Slice (row cfg data) 384 387 :=
  horizontal cfg data 384 3 (by decide +kernel)

theorem h387 : Slice (row cfg data) 387 390 :=
  horizontal cfg data 387 3 (by decide +kernel)

theorem h390 : Slice (row cfg data) 390 393 :=
  horizontal cfg data 390 3 (by decide +kernel)

theorem h393 : Slice (row cfg data) 393 396 :=
  horizontal cfg data 393 3 (by decide +kernel)

theorem h396 : Slice (row cfg data) 396 399 :=
  horizontal cfg data 396 3 (by decide +kernel)

theorem h399 : Slice (row cfg data) 399 402 :=
  horizontal cfg data 399 3 (by decide +kernel)

theorem h402 : Slice (row cfg data) 402 405 :=
  horizontal cfg data 402 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
