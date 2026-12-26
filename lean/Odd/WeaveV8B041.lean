import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1320 : Slice (row cfg data) 1320 1327 :=
  horizontal cfg data 1320 7 (by decide +kernel)

theorem h1327 : Slice (row cfg data) 1327 1334 :=
  horizontal cfg data 1327 7 (by decide +kernel)

theorem h1334 : Slice (row cfg data) 1334 1341 :=
  horizontal cfg data 1334 7 (by decide +kernel)

theorem h1341 : Slice (row cfg data) 1341 1348 :=
  horizontal cfg data 1341 7 (by decide +kernel)

theorem h1348 : Slice (row cfg data) 1348 1355 :=
  horizontal cfg data 1348 7 (by decide +kernel)

theorem h1355 : Slice (row cfg data) 1355 1362 :=
  horizontal cfg data 1355 7 (by decide +kernel)

theorem h1362 : Slice (row cfg data) 1362 1369 :=
  horizontal cfg data 1362 7 (by decide +kernel)

theorem h1369 : Slice (row cfg data) 1369 1376 :=
  horizontal cfg data 1369 7 (by decide +kernel)

theorem h1376 : Slice (row cfg data) 1376 1383 :=
  horizontal cfg data 1376 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
