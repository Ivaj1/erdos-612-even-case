import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1347 : Slice (row cfg data) 1347 1353 :=
  horizontal cfg data 1347 6 (by decide +kernel)

theorem lower1347 : Slice (lower data) 1347 1353 :=
  high data 1347 6 (by decide +kernel)

theorem h1353 : Slice (row cfg data) 1353 1359 :=
  horizontal cfg data 1353 6 (by decide +kernel)

theorem lower1353 : Slice (lower data) 1353 1359 :=
  high data 1353 6 (by decide +kernel)

theorem h1359 : Slice (row cfg data) 1359 1366 :=
  horizontal cfg data 1359 7 (by decide +kernel)

theorem lower1359 : Slice (lower data) 1359 1366 :=
  high data 1359 7 (by decide +kernel)

theorem h1366 : Slice (row cfg data) 1366 1373 :=
  horizontal cfg data 1366 7 (by decide +kernel)

theorem lower1366 : Slice (lower data) 1366 1373 :=
  high data 1366 7 (by decide +kernel)

theorem h1373 : Slice (row cfg data) 1373 1380 :=
  horizontal cfg data 1373 7 (by decide +kernel)

theorem lower1373 : Slice (lower data) 1373 1380 :=
  high data 1373 7 (by decide +kernel)

theorem h1380 : Slice (row cfg data) 1380 1387 :=
  horizontal cfg data 1380 7 (by decide +kernel)

theorem lower1380 : Slice (lower data) 1380 1387 :=
  high data 1380 7 (by decide +kernel)

theorem h1387 : Slice (row cfg data) 1387 1394 :=
  horizontal cfg data 1387 7 (by decide +kernel)

theorem lower1387 : Slice (lower data) 1387 1394 :=
  high data 1387 7 (by decide +kernel)

theorem h1394 : Slice (row cfg data) 1394 1401 :=
  horizontal cfg data 1394 7 (by decide +kernel)

theorem lower1394 : Slice (lower data) 1394 1401 :=
  high data 1394 7 (by decide +kernel)

theorem h1401 : Slice (row cfg data) 1401 1408 :=
  horizontal cfg data 1401 7 (by decide +kernel)

theorem lower1401 : Slice (lower data) 1401 1408 :=
  high data 1401 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
