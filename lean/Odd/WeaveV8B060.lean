import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2538 : Slice (row cfg data) 2538 2601 :=
  horizontal cfg data 2538 63 (by decide +kernel)

theorem h2601 : Slice (row cfg data) 2601 2688 :=
  horizontal cfg data 2601 87 (by decide +kernel)

theorem h2688 : Slice (row cfg data) 2688 2848 :=
  horizontal cfg data 2688 160 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
