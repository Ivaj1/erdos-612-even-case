import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h450 : Slice (row cfg data) 450 453 :=
  horizontal cfg data 450 3 (by decide +kernel)

theorem lower450 : Slice (lower data) 450 453 :=
  high data 450 3 (by decide +kernel)

theorem h453 : Slice (row cfg data) 453 456 :=
  horizontal cfg data 453 3 (by decide +kernel)

theorem lower453 : Slice (lower data) 453 456 :=
  high data 453 3 (by decide +kernel)

theorem h456 : Slice (row cfg data) 456 459 :=
  horizontal cfg data 456 3 (by decide +kernel)

theorem lower456 : Slice (lower data) 456 459 :=
  high data 456 3 (by decide +kernel)

theorem h459 : Slice (row cfg data) 459 462 :=
  horizontal cfg data 459 3 (by decide +kernel)

theorem lower459 : Slice (lower data) 459 462 :=
  high data 459 3 (by decide +kernel)

theorem h462 : Slice (row cfg data) 462 465 :=
  horizontal cfg data 462 3 (by decide +kernel)

theorem lower462 : Slice (lower data) 462 465 :=
  high data 462 3 (by decide +kernel)

theorem h465 : Slice (row cfg data) 465 468 :=
  horizontal cfg data 465 3 (by decide +kernel)

theorem lower465 : Slice (lower data) 465 468 :=
  high data 465 3 (by decide +kernel)

theorem h468 : Slice (row cfg data) 468 471 :=
  horizontal cfg data 468 3 (by decide +kernel)

theorem lower468 : Slice (lower data) 468 471 :=
  high data 468 3 (by decide +kernel)

theorem h471 : Slice (row cfg data) 471 474 :=
  horizontal cfg data 471 3 (by decide +kernel)

theorem lower471 : Slice (lower data) 471 474 :=
  high data 471 3 (by decide +kernel)

theorem h474 : Slice (row cfg data) 474 477 :=
  horizontal cfg data 474 3 (by decide +kernel)

theorem lower474 : Slice (lower data) 474 477 :=
  high data 474 3 (by decide +kernel)

theorem h477 : Slice (row cfg data) 477 480 :=
  horizontal cfg data 477 3 (by decide +kernel)

theorem lower477 : Slice (lower data) 477 480 :=
  high data 477 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
