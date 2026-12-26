import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1194 : Slice (row cfg data) 1194 1201 :=
  horizontal cfg data 1194 7 (by decide +kernel)

theorem h1201 : Slice (row cfg data) 1201 1208 :=
  horizontal cfg data 1201 7 (by decide +kernel)

theorem h1208 : Slice (row cfg data) 1208 1215 :=
  horizontal cfg data 1208 7 (by decide +kernel)

theorem h1215 : Slice (row cfg data) 1215 1222 :=
  horizontal cfg data 1215 7 (by decide +kernel)

theorem h1222 : Slice (row cfg data) 1222 1229 :=
  horizontal cfg data 1222 7 (by decide +kernel)

theorem h1229 : Slice (row cfg data) 1229 1236 :=
  horizontal cfg data 1229 7 (by decide +kernel)

theorem h1236 : Slice (row cfg data) 1236 1243 :=
  horizontal cfg data 1236 7 (by decide +kernel)

theorem h1243 : Slice (row cfg data) 1243 1250 :=
  horizontal cfg data 1243 7 (by decide +kernel)

theorem h1250 : Slice (row cfg data) 1250 1257 :=
  horizontal cfg data 1250 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
