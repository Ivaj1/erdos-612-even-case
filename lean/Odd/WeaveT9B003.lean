import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h31 : Slice (row cfg data) 31 32 :=
  horizontal cfg data 31 1 (by decide +kernel)

theorem h32 : Slice (row cfg data) 32 33 :=
  horizontal cfg data 32 1 (by decide +kernel)

theorem h33 : Slice (row cfg data) 33 34 :=
  horizontal cfg data 33 1 (by decide +kernel)

theorem h34 : Slice (row cfg data) 34 35 :=
  horizontal cfg data 34 1 (by decide +kernel)

theorem h35 : Slice (row cfg data) 35 36 :=
  horizontal cfg data 35 1 (by decide +kernel)

theorem h36 : Slice (row cfg data) 36 37 :=
  horizontal cfg data 36 1 (by decide +kernel)

theorem h37 : Slice (row cfg data) 37 38 :=
  horizontal cfg data 37 1 (by decide +kernel)

theorem h38 : Slice (row cfg data) 38 39 :=
  horizontal cfg data 38 1 (by decide +kernel)

theorem h39 : Slice (row cfg data) 39 40 :=
  horizontal cfg data 39 1 (by decide +kernel)

theorem h40 : Slice (row cfg data) 40 41 :=
  horizontal cfg data 40 1 (by decide +kernel)

end E612.Odd.Weave.T9
