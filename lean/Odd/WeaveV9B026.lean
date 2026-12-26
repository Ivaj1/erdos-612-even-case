import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h537 : Slice (row cfg data) 537 540 :=
  horizontal cfg data 537 3 (by decide +kernel)

theorem lower537 : Slice (lower data) 537 540 :=
  high data 537 3 (by decide +kernel)

theorem h540 : Slice (row cfg data) 540 543 :=
  horizontal cfg data 540 3 (by decide +kernel)

theorem lower540 : Slice (lower data) 540 543 :=
  high data 540 3 (by decide +kernel)

theorem h543 : Slice (row cfg data) 543 546 :=
  horizontal cfg data 543 3 (by decide +kernel)

theorem lower543 : Slice (lower data) 543 546 :=
  high data 543 3 (by decide +kernel)

theorem h546 : Slice (row cfg data) 546 549 :=
  horizontal cfg data 546 3 (by decide +kernel)

theorem lower546 : Slice (lower data) 546 549 :=
  high data 546 3 (by decide +kernel)

theorem h549 : Slice (row cfg data) 549 552 :=
  horizontal cfg data 549 3 (by decide +kernel)

theorem lower549 : Slice (lower data) 549 552 :=
  high data 549 3 (by decide +kernel)

theorem h552 : Slice (row cfg data) 552 555 :=
  horizontal cfg data 552 3 (by decide +kernel)

theorem lower552 : Slice (lower data) 552 555 :=
  high data 552 3 (by decide +kernel)

theorem h555 : Slice (row cfg data) 555 558 :=
  horizontal cfg data 555 3 (by decide +kernel)

theorem lower555 : Slice (lower data) 555 558 :=
  high data 555 3 (by decide +kernel)

theorem h558 : Slice (row cfg data) 558 561 :=
  horizontal cfg data 558 3 (by decide +kernel)

theorem lower558 : Slice (lower data) 558 561 :=
  high data 558 3 (by decide +kernel)

theorem h561 : Slice (row cfg data) 561 564 :=
  horizontal cfg data 561 3 (by decide +kernel)

theorem lower561 : Slice (lower data) 561 564 :=
  high data 561 3 (by decide +kernel)

theorem h564 : Slice (row cfg data) 564 567 :=
  horizontal cfg data 564 3 (by decide +kernel)

theorem lower564 : Slice (lower data) 564 567 :=
  high data 564 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
