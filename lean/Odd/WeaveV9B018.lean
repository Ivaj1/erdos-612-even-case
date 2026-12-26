import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h300 : Slice (row cfg data) 300 303 :=
  horizontal cfg data 300 3 (by decide +kernel)

theorem lower300 : Slice (lower data) 300 303 :=
  high data 300 3 (by decide +kernel)

theorem h303 : Slice (row cfg data) 303 306 :=
  horizontal cfg data 303 3 (by decide +kernel)

theorem lower303 : Slice (lower data) 303 306 :=
  high data 303 3 (by decide +kernel)

theorem h306 : Slice (row cfg data) 306 309 :=
  horizontal cfg data 306 3 (by decide +kernel)

theorem lower306 : Slice (lower data) 306 309 :=
  high data 306 3 (by decide +kernel)

theorem h309 : Slice (row cfg data) 309 312 :=
  horizontal cfg data 309 3 (by decide +kernel)

theorem lower309 : Slice (lower data) 309 312 :=
  high data 309 3 (by decide +kernel)

theorem h312 : Slice (row cfg data) 312 315 :=
  horizontal cfg data 312 3 (by decide +kernel)

theorem lower312 : Slice (lower data) 312 315 :=
  high data 312 3 (by decide +kernel)

theorem h315 : Slice (row cfg data) 315 318 :=
  horizontal cfg data 315 3 (by decide +kernel)

theorem lower315 : Slice (lower data) 315 318 :=
  high data 315 3 (by decide +kernel)

theorem h318 : Slice (row cfg data) 318 321 :=
  horizontal cfg data 318 3 (by decide +kernel)

theorem lower318 : Slice (lower data) 318 321 :=
  high data 318 3 (by decide +kernel)

theorem h321 : Slice (row cfg data) 321 324 :=
  horizontal cfg data 321 3 (by decide +kernel)

theorem lower321 : Slice (lower data) 321 324 :=
  high data 321 3 (by decide +kernel)

theorem h324 : Slice (row cfg data) 324 327 :=
  horizontal cfg data 324 3 (by decide +kernel)

theorem lower324 : Slice (lower data) 324 327 :=
  high data 324 3 (by decide +kernel)

theorem h327 : Slice (row cfg data) 327 330 :=
  horizontal cfg data 327 3 (by decide +kernel)

theorem lower327 : Slice (lower data) 327 330 :=
  high data 327 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
