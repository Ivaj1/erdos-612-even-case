import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h273 : Slice (row cfg data) 273 276 :=
  horizontal cfg data 273 3 (by decide +kernel)

theorem lower273 : Slice (lower data) 273 276 :=
  high data 273 3 (by decide +kernel)

theorem h276 : Slice (row cfg data) 276 279 :=
  horizontal cfg data 276 3 (by decide +kernel)

theorem lower276 : Slice (lower data) 276 279 :=
  high data 276 3 (by decide +kernel)

theorem h279 : Slice (row cfg data) 279 282 :=
  horizontal cfg data 279 3 (by decide +kernel)

theorem lower279 : Slice (lower data) 279 282 :=
  high data 279 3 (by decide +kernel)

theorem h282 : Slice (row cfg data) 282 285 :=
  horizontal cfg data 282 3 (by decide +kernel)

theorem lower282 : Slice (lower data) 282 285 :=
  high data 282 3 (by decide +kernel)

theorem h285 : Slice (row cfg data) 285 288 :=
  horizontal cfg data 285 3 (by decide +kernel)

theorem lower285 : Slice (lower data) 285 288 :=
  high data 285 3 (by decide +kernel)

theorem h288 : Slice (row cfg data) 288 291 :=
  horizontal cfg data 288 3 (by decide +kernel)

theorem lower288 : Slice (lower data) 288 291 :=
  high data 288 3 (by decide +kernel)

theorem h291 : Slice (row cfg data) 291 294 :=
  horizontal cfg data 291 3 (by decide +kernel)

theorem lower291 : Slice (lower data) 291 294 :=
  high data 291 3 (by decide +kernel)

theorem h294 : Slice (row cfg data) 294 297 :=
  horizontal cfg data 294 3 (by decide +kernel)

theorem lower294 : Slice (lower data) 294 297 :=
  high data 294 3 (by decide +kernel)

theorem h297 : Slice (row cfg data) 297 300 :=
  horizontal cfg data 297 3 (by decide +kernel)

theorem lower297 : Slice (lower data) 297 300 :=
  high data 297 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
