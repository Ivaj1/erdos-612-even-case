import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1383 : Slice (row cfg data) 1383 1390 :=
  horizontal cfg data 1383 7 (by decide +kernel)

theorem h1390 : Slice (row cfg data) 1390 1397 :=
  horizontal cfg data 1390 7 (by decide +kernel)

theorem h1397 : Slice (row cfg data) 1397 1404 :=
  horizontal cfg data 1397 7 (by decide +kernel)

theorem h1404 : Slice (row cfg data) 1404 1411 :=
  horizontal cfg data 1404 7 (by decide +kernel)

theorem h1411 : Slice (row cfg data) 1411 1418 :=
  horizontal cfg data 1411 7 (by decide +kernel)

theorem h1418 : Slice (row cfg data) 1418 1425 :=
  horizontal cfg data 1418 7 (by decide +kernel)

theorem h1425 : Slice (row cfg data) 1425 1432 :=
  horizontal cfg data 1425 7 (by decide +kernel)

theorem h1432 : Slice (row cfg data) 1432 1439 :=
  horizontal cfg data 1432 7 (by decide +kernel)

theorem h1439 : Slice (row cfg data) 1439 1446 :=
  horizontal cfg data 1439 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
