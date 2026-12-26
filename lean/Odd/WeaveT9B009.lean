import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h98 : Slice (row cfg data) 98 99 :=
  horizontal cfg data 98 1 (by decide +kernel)

theorem h99 : Slice (row cfg data) 99 100 :=
  horizontal cfg data 99 1 (by decide +kernel)

theorem h100 : Slice (row cfg data) 100 101 :=
  horizontal cfg data 100 1 (by decide +kernel)

theorem h101 : Slice (row cfg data) 101 102 :=
  horizontal cfg data 101 1 (by decide +kernel)

theorem h102 : Slice (row cfg data) 102 103 :=
  horizontal cfg data 102 1 (by decide +kernel)

theorem h103 : Slice (row cfg data) 103 104 :=
  horizontal cfg data 103 1 (by decide +kernel)

theorem h104 : Slice (row cfg data) 104 105 :=
  horizontal cfg data 104 1 (by decide +kernel)

theorem h105 : Slice (row cfg data) 105 106 :=
  horizontal cfg data 105 1 (by decide +kernel)

theorem h106 : Slice (row cfg data) 106 107 :=
  horizontal cfg data 106 1 (by decide +kernel)

theorem h107 : Slice (row cfg data) 107 108 :=
  horizontal cfg data 107 1 (by decide +kernel)

theorem h108 : Slice (row cfg data) 108 109 :=
  horizontal cfg data 108 1 (by decide +kernel)

theorem h109 : Slice (row cfg data) 109 110 :=
  horizontal cfg data 109 1 (by decide +kernel)

theorem h110 : Slice (row cfg data) 110 111 :=
  horizontal cfg data 110 1 (by decide +kernel)

theorem h111 : Slice (row cfg data) 111 112 :=
  horizontal cfg data 111 1 (by decide +kernel)

theorem h112 : Slice (row cfg data) 112 113 :=
  horizontal cfg data 112 1 (by decide +kernel)

end E612.Odd.Weave.T9
