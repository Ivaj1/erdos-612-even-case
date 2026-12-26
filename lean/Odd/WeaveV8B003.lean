import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

theorem h41 : Slice (row cfg data) 41 42 :=
  horizontal cfg data 41 1 (by decide +kernel)

theorem h42 : Slice (row cfg data) 42 43 :=
  horizontal cfg data 42 1 (by decide +kernel)

theorem h43 : Slice (row cfg data) 43 44 :=
  horizontal cfg data 43 1 (by decide +kernel)

theorem h44 : Slice (row cfg data) 44 45 :=
  horizontal cfg data 44 1 (by decide +kernel)

theorem h45 : Slice (row cfg data) 45 46 :=
  horizontal cfg data 45 1 (by decide +kernel)

theorem h46 : Slice (row cfg data) 46 47 :=
  horizontal cfg data 46 1 (by decide +kernel)

theorem h47 : Slice (row cfg data) 47 48 :=
  horizontal cfg data 47 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
