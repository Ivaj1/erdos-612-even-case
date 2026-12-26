import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h489 : Slice (row cfg data) 489 492 :=
  horizontal cfg data 489 3 (by decide +kernel)

theorem h492 : Slice (row cfg data) 492 495 :=
  horizontal cfg data 492 3 (by decide +kernel)

theorem h495 : Slice (row cfg data) 495 498 :=
  horizontal cfg data 495 3 (by decide +kernel)

theorem h498 : Slice (row cfg data) 498 501 :=
  horizontal cfg data 498 3 (by decide +kernel)

theorem h501 : Slice (row cfg data) 501 504 :=
  horizontal cfg data 501 3 (by decide +kernel)

theorem h504 : Slice (row cfg data) 504 507 :=
  horizontal cfg data 504 3 (by decide +kernel)

theorem h507 : Slice (row cfg data) 507 510 :=
  horizontal cfg data 507 3 (by decide +kernel)

theorem h510 : Slice (row cfg data) 510 513 :=
  horizontal cfg data 510 3 (by decide +kernel)

theorem h513 : Slice (row cfg data) 513 516 :=
  horizontal cfg data 513 3 (by decide +kernel)

theorem h516 : Slice (row cfg data) 516 519 :=
  horizontal cfg data 516 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
