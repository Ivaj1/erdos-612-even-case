import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1347 : Slice (row cfg data) 1347 1353 :=
  horizontal cfg data 1347 6 (by decide +kernel)

theorem h1353 : Slice (row cfg data) 1353 1359 :=
  horizontal cfg data 1353 6 (by decide +kernel)

theorem h1359 : Slice (row cfg data) 1359 1366 :=
  horizontal cfg data 1359 7 (by decide +kernel)

theorem h1366 : Slice (row cfg data) 1366 1373 :=
  horizontal cfg data 1366 7 (by decide +kernel)

theorem h1373 : Slice (row cfg data) 1373 1380 :=
  horizontal cfg data 1373 7 (by decide +kernel)

theorem h1380 : Slice (row cfg data) 1380 1387 :=
  horizontal cfg data 1380 7 (by decide +kernel)

theorem h1387 : Slice (row cfg data) 1387 1394 :=
  horizontal cfg data 1387 7 (by decide +kernel)

theorem h1394 : Slice (row cfg data) 1394 1401 :=
  horizontal cfg data 1394 7 (by decide +kernel)

theorem h1401 : Slice (row cfg data) 1401 1408 :=
  horizontal cfg data 1401 7 (by decide +kernel)

end E612.Odd.Weave.T9
