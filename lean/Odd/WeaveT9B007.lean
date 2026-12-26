import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h70 : Slice (row cfg data) 70 71 :=
  horizontal cfg data 70 1 (by decide +kernel)

theorem h71 : Slice (row cfg data) 71 72 :=
  horizontal cfg data 71 1 (by decide +kernel)

theorem h72 : Slice (row cfg data) 72 73 :=
  horizontal cfg data 72 1 (by decide +kernel)

theorem h73 : Slice (row cfg data) 73 74 :=
  horizontal cfg data 73 1 (by decide +kernel)

theorem h74 : Slice (row cfg data) 74 75 :=
  horizontal cfg data 74 1 (by decide +kernel)

theorem h75 : Slice (row cfg data) 75 76 :=
  horizontal cfg data 75 1 (by decide +kernel)

theorem h76 : Slice (row cfg data) 76 77 :=
  horizontal cfg data 76 1 (by decide +kernel)

theorem h77 : Slice (row cfg data) 77 78 :=
  horizontal cfg data 77 1 (by decide +kernel)

theorem h78 : Slice (row cfg data) 78 79 :=
  horizontal cfg data 78 1 (by decide +kernel)

theorem h79 : Slice (row cfg data) 79 80 :=
  horizontal cfg data 79 1 (by decide +kernel)

theorem h80 : Slice (row cfg data) 80 81 :=
  horizontal cfg data 80 1 (by decide +kernel)

theorem h81 : Slice (row cfg data) 81 82 :=
  horizontal cfg data 81 1 (by decide +kernel)

theorem h82 : Slice (row cfg data) 82 83 :=
  horizontal cfg data 82 1 (by decide +kernel)

end E612.Odd.Weave.T9
