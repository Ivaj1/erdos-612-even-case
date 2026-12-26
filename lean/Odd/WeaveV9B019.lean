import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h330 : Slice (row cfg data) 330 333 :=
  horizontal cfg data 330 3 (by decide +kernel)

theorem lower330 : Slice (lower data) 330 333 :=
  high data 330 3 (by decide +kernel)

theorem h333 : Slice (row cfg data) 333 336 :=
  horizontal cfg data 333 3 (by decide +kernel)

theorem lower333 : Slice (lower data) 333 336 :=
  high data 333 3 (by decide +kernel)

theorem h336 : Slice (row cfg data) 336 339 :=
  horizontal cfg data 336 3 (by decide +kernel)

theorem lower336 : Slice (lower data) 336 339 :=
  high data 336 3 (by decide +kernel)

theorem h339 : Slice (row cfg data) 339 342 :=
  horizontal cfg data 339 3 (by decide +kernel)

theorem lower339 : Slice (lower data) 339 342 :=
  high data 339 3 (by decide +kernel)

theorem h342 : Slice (row cfg data) 342 345 :=
  horizontal cfg data 342 3 (by decide +kernel)

theorem lower342 : Slice (lower data) 342 345 :=
  high data 342 3 (by decide +kernel)

theorem h345 : Slice (row cfg data) 345 348 :=
  horizontal cfg data 345 3 (by decide +kernel)

theorem lower345 : Slice (lower data) 345 348 :=
  high data 345 3 (by decide +kernel)

theorem h348 : Slice (row cfg data) 348 351 :=
  horizontal cfg data 348 3 (by decide +kernel)

theorem lower348 : Slice (lower data) 348 351 :=
  high data 348 3 (by decide +kernel)

theorem h351 : Slice (row cfg data) 351 354 :=
  horizontal cfg data 351 3 (by decide +kernel)

theorem lower351 : Slice (lower data) 351 354 :=
  high data 351 3 (by decide +kernel)

theorem h354 : Slice (row cfg data) 354 357 :=
  horizontal cfg data 354 3 (by decide +kernel)

theorem lower354 : Slice (lower data) 354 357 :=
  high data 354 3 (by decide +kernel)

theorem h357 : Slice (row cfg data) 357 360 :=
  horizontal cfg data 357 3 (by decide +kernel)

theorem lower357 : Slice (lower data) 357 360 :=
  high data 357 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
