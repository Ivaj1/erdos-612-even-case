import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1293 : Slice (row cfg data) 1293 1299 :=
  horizontal cfg data 1293 6 (by decide +kernel)

theorem h1299 : Slice (row cfg data) 1299 1305 :=
  horizontal cfg data 1299 6 (by decide +kernel)

theorem h1305 : Slice (row cfg data) 1305 1311 :=
  horizontal cfg data 1305 6 (by decide +kernel)

theorem h1311 : Slice (row cfg data) 1311 1317 :=
  horizontal cfg data 1311 6 (by decide +kernel)

theorem h1317 : Slice (row cfg data) 1317 1323 :=
  horizontal cfg data 1317 6 (by decide +kernel)

theorem h1323 : Slice (row cfg data) 1323 1329 :=
  horizontal cfg data 1323 6 (by decide +kernel)

theorem h1329 : Slice (row cfg data) 1329 1335 :=
  horizontal cfg data 1329 6 (by decide +kernel)

theorem h1335 : Slice (row cfg data) 1335 1341 :=
  horizontal cfg data 1335 6 (by decide +kernel)

theorem h1341 : Slice (row cfg data) 1341 1347 :=
  horizontal cfg data 1341 6 (by decide +kernel)

end E612.Odd.Weave.T9
