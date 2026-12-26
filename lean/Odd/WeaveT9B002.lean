import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h21 : Slice (row cfg data) 21 22 :=
  horizontal cfg data 21 1 (by decide +kernel)

theorem h22 : Slice (row cfg data) 22 23 :=
  horizontal cfg data 22 1 (by decide +kernel)

theorem h23 : Slice (row cfg data) 23 24 :=
  horizontal cfg data 23 1 (by decide +kernel)

theorem h24 : Slice (row cfg data) 24 25 :=
  horizontal cfg data 24 1 (by decide +kernel)

theorem h25 : Slice (row cfg data) 25 26 :=
  horizontal cfg data 25 1 (by decide +kernel)

theorem h26 : Slice (row cfg data) 26 27 :=
  horizontal cfg data 26 1 (by decide +kernel)

theorem h27 : Slice (row cfg data) 27 28 :=
  horizontal cfg data 27 1 (by decide +kernel)

theorem h28 : Slice (row cfg data) 28 29 :=
  horizontal cfg data 28 1 (by decide +kernel)

theorem h29 : Slice (row cfg data) 29 30 :=
  horizontal cfg data 29 1 (by decide +kernel)

theorem h30 : Slice (row cfg data) 30 31 :=
  horizontal cfg data 30 1 (by decide +kernel)

end E612.Odd.Weave.T9
