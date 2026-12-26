import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1408 : Slice (row cfg data) 1408 1415 :=
  horizontal cfg data 1408 7 (by decide +kernel)

theorem h1415 : Slice (row cfg data) 1415 1422 :=
  horizontal cfg data 1415 7 (by decide +kernel)

theorem h1422 : Slice (row cfg data) 1422 1429 :=
  horizontal cfg data 1422 7 (by decide +kernel)

theorem h1429 : Slice (row cfg data) 1429 1436 :=
  horizontal cfg data 1429 7 (by decide +kernel)

theorem h1436 : Slice (row cfg data) 1436 1443 :=
  horizontal cfg data 1436 7 (by decide +kernel)

theorem h1443 : Slice (row cfg data) 1443 1450 :=
  horizontal cfg data 1443 7 (by decide +kernel)

theorem h1450 : Slice (row cfg data) 1450 1457 :=
  horizontal cfg data 1450 7 (by decide +kernel)

theorem h1457 : Slice (row cfg data) 1457 1464 :=
  horizontal cfg data 1457 7 (by decide +kernel)

theorem h1464 : Slice (row cfg data) 1464 1471 :=
  horizontal cfg data 1464 7 (by decide +kernel)

end E612.Odd.Weave.T9
