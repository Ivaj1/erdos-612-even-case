import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1257 : Slice (row cfg data) 1257 1264 :=
  horizontal cfg data 1257 7 (by decide +kernel)

theorem h1264 : Slice (row cfg data) 1264 1271 :=
  horizontal cfg data 1264 7 (by decide +kernel)

theorem h1271 : Slice (row cfg data) 1271 1278 :=
  horizontal cfg data 1271 7 (by decide +kernel)

theorem h1278 : Slice (row cfg data) 1278 1285 :=
  horizontal cfg data 1278 7 (by decide +kernel)

theorem h1285 : Slice (row cfg data) 1285 1292 :=
  horizontal cfg data 1285 7 (by decide +kernel)

theorem h1292 : Slice (row cfg data) 1292 1299 :=
  horizontal cfg data 1292 7 (by decide +kernel)

theorem h1299 : Slice (row cfg data) 1299 1306 :=
  horizontal cfg data 1299 7 (by decide +kernel)

theorem h1306 : Slice (row cfg data) 1306 1313 :=
  horizontal cfg data 1306 7 (by decide +kernel)

theorem h1313 : Slice (row cfg data) 1313 1320 :=
  horizontal cfg data 1313 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
