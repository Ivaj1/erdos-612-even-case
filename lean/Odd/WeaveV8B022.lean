import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h459 : Slice (row cfg data) 459 462 :=
  horizontal cfg data 459 3 (by decide +kernel)

theorem h462 : Slice (row cfg data) 462 465 :=
  horizontal cfg data 462 3 (by decide +kernel)

theorem h465 : Slice (row cfg data) 465 468 :=
  horizontal cfg data 465 3 (by decide +kernel)

theorem h468 : Slice (row cfg data) 468 471 :=
  horizontal cfg data 468 3 (by decide +kernel)

theorem h471 : Slice (row cfg data) 471 474 :=
  horizontal cfg data 471 3 (by decide +kernel)

theorem h474 : Slice (row cfg data) 474 477 :=
  horizontal cfg data 474 3 (by decide +kernel)

theorem h477 : Slice (row cfg data) 477 480 :=
  horizontal cfg data 477 3 (by decide +kernel)

theorem h480 : Slice (row cfg data) 480 483 :=
  horizontal cfg data 480 3 (by decide +kernel)

theorem h483 : Slice (row cfg data) 483 486 :=
  horizontal cfg data 483 3 (by decide +kernel)

theorem h486 : Slice (row cfg data) 486 489 :=
  horizontal cfg data 486 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
