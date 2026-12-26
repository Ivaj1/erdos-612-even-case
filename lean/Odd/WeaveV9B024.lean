import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h480 : Slice (row cfg data) 480 483 :=
  horizontal cfg data 480 3 (by decide +kernel)

theorem lower480 : Slice (lower data) 480 483 :=
  high data 480 3 (by decide +kernel)

theorem h483 : Slice (row cfg data) 483 486 :=
  horizontal cfg data 483 3 (by decide +kernel)

theorem lower483 : Slice (lower data) 483 486 :=
  high data 483 3 (by decide +kernel)

theorem h486 : Slice (row cfg data) 486 489 :=
  horizontal cfg data 486 3 (by decide +kernel)

theorem lower486 : Slice (lower data) 486 489 :=
  high data 486 3 (by decide +kernel)

theorem h489 : Slice (row cfg data) 489 492 :=
  horizontal cfg data 489 3 (by decide +kernel)

theorem lower489 : Slice (lower data) 489 492 :=
  high data 489 3 (by decide +kernel)

theorem h492 : Slice (row cfg data) 492 495 :=
  horizontal cfg data 492 3 (by decide +kernel)

theorem lower492 : Slice (lower data) 492 495 :=
  high data 492 3 (by decide +kernel)

theorem h495 : Slice (row cfg data) 495 498 :=
  horizontal cfg data 495 3 (by decide +kernel)

theorem lower495 : Slice (lower data) 495 498 :=
  high data 495 3 (by decide +kernel)

theorem h498 : Slice (row cfg data) 498 501 :=
  horizontal cfg data 498 3 (by decide +kernel)

theorem lower498 : Slice (lower data) 498 501 :=
  high data 498 3 (by decide +kernel)

theorem h501 : Slice (row cfg data) 501 504 :=
  horizontal cfg data 501 3 (by decide +kernel)

theorem lower501 : Slice (lower data) 501 504 :=
  high data 501 3 (by decide +kernel)

theorem h504 : Slice (row cfg data) 504 507 :=
  horizontal cfg data 504 3 (by decide +kernel)

theorem lower504 : Slice (lower data) 504 507 :=
  high data 504 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
