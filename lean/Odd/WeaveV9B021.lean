import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h390 : Slice (row cfg data) 390 393 :=
  horizontal cfg data 390 3 (by decide +kernel)

theorem lower390 : Slice (lower data) 390 393 :=
  high data 390 3 (by decide +kernel)

theorem h393 : Slice (row cfg data) 393 396 :=
  horizontal cfg data 393 3 (by decide +kernel)

theorem lower393 : Slice (lower data) 393 396 :=
  high data 393 3 (by decide +kernel)

theorem h396 : Slice (row cfg data) 396 399 :=
  horizontal cfg data 396 3 (by decide +kernel)

theorem lower396 : Slice (lower data) 396 399 :=
  high data 396 3 (by decide +kernel)

theorem h399 : Slice (row cfg data) 399 402 :=
  horizontal cfg data 399 3 (by decide +kernel)

theorem lower399 : Slice (lower data) 399 402 :=
  high data 399 3 (by decide +kernel)

theorem h402 : Slice (row cfg data) 402 405 :=
  horizontal cfg data 402 3 (by decide +kernel)

theorem lower402 : Slice (lower data) 402 405 :=
  high data 402 3 (by decide +kernel)

theorem h405 : Slice (row cfg data) 405 408 :=
  horizontal cfg data 405 3 (by decide +kernel)

theorem lower405 : Slice (lower data) 405 408 :=
  high data 405 3 (by decide +kernel)

theorem h408 : Slice (row cfg data) 408 411 :=
  horizontal cfg data 408 3 (by decide +kernel)

theorem lower408 : Slice (lower data) 408 411 :=
  high data 408 3 (by decide +kernel)

theorem h411 : Slice (row cfg data) 411 414 :=
  horizontal cfg data 411 3 (by decide +kernel)

theorem lower411 : Slice (lower data) 411 414 :=
  high data 411 3 (by decide +kernel)

theorem h414 : Slice (row cfg data) 414 417 :=
  horizontal cfg data 414 3 (by decide +kernel)

theorem lower414 : Slice (lower data) 414 417 :=
  high data 414 3 (by decide +kernel)

theorem h417 : Slice (row cfg data) 417 420 :=
  horizontal cfg data 417 3 (by decide +kernel)

theorem lower417 : Slice (lower data) 417 420 :=
  high data 417 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
