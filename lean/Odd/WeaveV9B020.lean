import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h360 : Slice (row cfg data) 360 363 :=
  horizontal cfg data 360 3 (by decide +kernel)

theorem lower360 : Slice (lower data) 360 363 :=
  high data 360 3 (by decide +kernel)

theorem h363 : Slice (row cfg data) 363 366 :=
  horizontal cfg data 363 3 (by decide +kernel)

theorem lower363 : Slice (lower data) 363 366 :=
  high data 363 3 (by decide +kernel)

theorem h366 : Slice (row cfg data) 366 369 :=
  horizontal cfg data 366 3 (by decide +kernel)

theorem lower366 : Slice (lower data) 366 369 :=
  high data 366 3 (by decide +kernel)

theorem h369 : Slice (row cfg data) 369 372 :=
  horizontal cfg data 369 3 (by decide +kernel)

theorem lower369 : Slice (lower data) 369 372 :=
  high data 369 3 (by decide +kernel)

theorem h372 : Slice (row cfg data) 372 375 :=
  horizontal cfg data 372 3 (by decide +kernel)

theorem lower372 : Slice (lower data) 372 375 :=
  high data 372 3 (by decide +kernel)

theorem h375 : Slice (row cfg data) 375 378 :=
  horizontal cfg data 375 3 (by decide +kernel)

theorem lower375 : Slice (lower data) 375 378 :=
  high data 375 3 (by decide +kernel)

theorem h378 : Slice (row cfg data) 378 381 :=
  horizontal cfg data 378 3 (by decide +kernel)

theorem lower378 : Slice (lower data) 378 381 :=
  high data 378 3 (by decide +kernel)

theorem h381 : Slice (row cfg data) 381 384 :=
  horizontal cfg data 381 3 (by decide +kernel)

theorem lower381 : Slice (lower data) 381 384 :=
  high data 381 3 (by decide +kernel)

theorem h384 : Slice (row cfg data) 384 387 :=
  horizontal cfg data 384 3 (by decide +kernel)

theorem lower384 : Slice (lower data) 384 387 :=
  high data 384 3 (by decide +kernel)

theorem h387 : Slice (row cfg data) 387 390 :=
  horizontal cfg data 387 3 (by decide +kernel)

theorem lower387 : Slice (lower data) 387 390 :=
  high data 387 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
