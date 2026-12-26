import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h507 : Slice (row cfg data) 507 510 :=
  horizontal cfg data 507 3 (by decide +kernel)

theorem h510 : Slice (row cfg data) 510 513 :=
  horizontal cfg data 510 3 (by decide +kernel)

theorem h513 : Slice (row cfg data) 513 516 :=
  horizontal cfg data 513 3 (by decide +kernel)

theorem h516 : Slice (row cfg data) 516 519 :=
  horizontal cfg data 516 3 (by decide +kernel)

theorem h519 : Slice (row cfg data) 519 522 :=
  horizontal cfg data 519 3 (by decide +kernel)

theorem h522 : Slice (row cfg data) 522 525 :=
  horizontal cfg data 522 3 (by decide +kernel)

theorem h525 : Slice (row cfg data) 525 528 :=
  horizontal cfg data 525 3 (by decide +kernel)

theorem h528 : Slice (row cfg data) 528 531 :=
  horizontal cfg data 528 3 (by decide +kernel)

theorem h531 : Slice (row cfg data) 531 534 :=
  horizontal cfg data 531 3 (by decide +kernel)

theorem h534 : Slice (row cfg data) 534 537 :=
  horizontal cfg data 534 3 (by decide +kernel)

end E612.Odd.Weave.T9
