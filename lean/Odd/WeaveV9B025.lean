import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h507 : Slice (row cfg data) 507 510 :=
  horizontal cfg data 507 3 (by decide +kernel)

theorem lower507 : Slice (lower data) 507 510 :=
  high data 507 3 (by decide +kernel)

theorem h510 : Slice (row cfg data) 510 513 :=
  horizontal cfg data 510 3 (by decide +kernel)

theorem lower510 : Slice (lower data) 510 513 :=
  high data 510 3 (by decide +kernel)

theorem h513 : Slice (row cfg data) 513 516 :=
  horizontal cfg data 513 3 (by decide +kernel)

theorem lower513 : Slice (lower data) 513 516 :=
  high data 513 3 (by decide +kernel)

theorem h516 : Slice (row cfg data) 516 519 :=
  horizontal cfg data 516 3 (by decide +kernel)

theorem lower516 : Slice (lower data) 516 519 :=
  high data 516 3 (by decide +kernel)

theorem h519 : Slice (row cfg data) 519 522 :=
  horizontal cfg data 519 3 (by decide +kernel)

theorem lower519 : Slice (lower data) 519 522 :=
  high data 519 3 (by decide +kernel)

theorem h522 : Slice (row cfg data) 522 525 :=
  horizontal cfg data 522 3 (by decide +kernel)

theorem lower522 : Slice (lower data) 522 525 :=
  high data 522 3 (by decide +kernel)

theorem h525 : Slice (row cfg data) 525 528 :=
  horizontal cfg data 525 3 (by decide +kernel)

theorem lower525 : Slice (lower data) 525 528 :=
  high data 525 3 (by decide +kernel)

theorem h528 : Slice (row cfg data) 528 531 :=
  horizontal cfg data 528 3 (by decide +kernel)

theorem lower528 : Slice (lower data) 528 531 :=
  high data 528 3 (by decide +kernel)

theorem h531 : Slice (row cfg data) 531 534 :=
  horizontal cfg data 531 3 (by decide +kernel)

theorem lower531 : Slice (lower data) 531 534 :=
  high data 531 3 (by decide +kernel)

theorem h534 : Slice (row cfg data) 534 537 :=
  horizontal cfg data 534 3 (by decide +kernel)

theorem lower534 : Slice (lower data) 534 537 :=
  high data 534 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
