import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h83 : Slice (row cfg data) 83 84 :=
  horizontal cfg data 83 1 (by decide +kernel)

theorem h84 : Slice (row cfg data) 84 85 :=
  horizontal cfg data 84 1 (by decide +kernel)

theorem h85 : Slice (row cfg data) 85 86 :=
  horizontal cfg data 85 1 (by decide +kernel)

theorem h86 : Slice (row cfg data) 86 87 :=
  horizontal cfg data 86 1 (by decide +kernel)

theorem h87 : Slice (row cfg data) 87 88 :=
  horizontal cfg data 87 1 (by decide +kernel)

theorem h88 : Slice (row cfg data) 88 89 :=
  horizontal cfg data 88 1 (by decide +kernel)

theorem h89 : Slice (row cfg data) 89 90 :=
  horizontal cfg data 89 1 (by decide +kernel)

theorem h90 : Slice (row cfg data) 90 91 :=
  horizontal cfg data 90 1 (by decide +kernel)

theorem h91 : Slice (row cfg data) 91 92 :=
  horizontal cfg data 91 1 (by decide +kernel)

theorem h92 : Slice (row cfg data) 92 93 :=
  horizontal cfg data 92 1 (by decide +kernel)

theorem h93 : Slice (row cfg data) 93 94 :=
  horizontal cfg data 93 1 (by decide +kernel)

theorem h94 : Slice (row cfg data) 94 95 :=
  horizontal cfg data 94 1 (by decide +kernel)

theorem h95 : Slice (row cfg data) 95 96 :=
  horizontal cfg data 95 1 (by decide +kernel)

theorem h96 : Slice (row cfg data) 96 97 :=
  horizontal cfg data 96 1 (by decide +kernel)

theorem h97 : Slice (row cfg data) 97 98 :=
  horizontal cfg data 97 1 (by decide +kernel)

end E612.Odd.Weave.T9
