import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h450 : Slice (row cfg data) 450 453 :=
  horizontal cfg data 450 3 (by decide +kernel)

theorem h453 : Slice (row cfg data) 453 456 :=
  horizontal cfg data 453 3 (by decide +kernel)

theorem h456 : Slice (row cfg data) 456 459 :=
  horizontal cfg data 456 3 (by decide +kernel)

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

end E612.Odd.Weave.T9
