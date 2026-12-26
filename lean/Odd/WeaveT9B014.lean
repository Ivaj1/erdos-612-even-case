import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h195 : Slice (row cfg data) 195 197 :=
  horizontal cfg data 195 2 (by decide +kernel)

theorem h197 : Slice (row cfg data) 197 199 :=
  horizontal cfg data 197 2 (by decide +kernel)

theorem h199 : Slice (row cfg data) 199 201 :=
  horizontal cfg data 199 2 (by decide +kernel)

theorem h201 : Slice (row cfg data) 201 203 :=
  horizontal cfg data 201 2 (by decide +kernel)

theorem h203 : Slice (row cfg data) 203 205 :=
  horizontal cfg data 203 2 (by decide +kernel)

theorem h205 : Slice (row cfg data) 205 207 :=
  horizontal cfg data 205 2 (by decide +kernel)

theorem h207 : Slice (row cfg data) 207 210 :=
  horizontal cfg data 207 3 (by decide +kernel)

theorem h210 : Slice (row cfg data) 210 213 :=
  horizontal cfg data 210 3 (by decide +kernel)

theorem h213 : Slice (row cfg data) 213 216 :=
  horizontal cfg data 213 3 (by decide +kernel)

theorem h216 : Slice (row cfg data) 216 219 :=
  horizontal cfg data 216 3 (by decide +kernel)

end E612.Odd.Weave.T9
