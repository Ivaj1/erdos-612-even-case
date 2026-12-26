import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1293 : Slice (row cfg data) 1293 1299 :=
  horizontal cfg data 1293 6 (by decide +kernel)

theorem lower1293 : Slice (lower data) 1293 1299 :=
  high data 1293 6 (by decide +kernel)

theorem h1299 : Slice (row cfg data) 1299 1305 :=
  horizontal cfg data 1299 6 (by decide +kernel)

theorem lower1299 : Slice (lower data) 1299 1305 :=
  high data 1299 6 (by decide +kernel)

theorem h1305 : Slice (row cfg data) 1305 1311 :=
  horizontal cfg data 1305 6 (by decide +kernel)

theorem lower1305 : Slice (lower data) 1305 1311 :=
  high data 1305 6 (by decide +kernel)

theorem h1311 : Slice (row cfg data) 1311 1317 :=
  horizontal cfg data 1311 6 (by decide +kernel)

theorem lower1311 : Slice (lower data) 1311 1317 :=
  high data 1311 6 (by decide +kernel)

theorem h1317 : Slice (row cfg data) 1317 1323 :=
  horizontal cfg data 1317 6 (by decide +kernel)

theorem lower1317 : Slice (lower data) 1317 1323 :=
  high data 1317 6 (by decide +kernel)

theorem h1323 : Slice (row cfg data) 1323 1329 :=
  horizontal cfg data 1323 6 (by decide +kernel)

theorem lower1323 : Slice (lower data) 1323 1329 :=
  high data 1323 6 (by decide +kernel)

theorem h1329 : Slice (row cfg data) 1329 1335 :=
  horizontal cfg data 1329 6 (by decide +kernel)

theorem lower1329 : Slice (lower data) 1329 1335 :=
  high data 1329 6 (by decide +kernel)

theorem h1335 : Slice (row cfg data) 1335 1341 :=
  horizontal cfg data 1335 6 (by decide +kernel)

theorem lower1335 : Slice (lower data) 1335 1341 :=
  high data 1335 6 (by decide +kernel)

theorem h1341 : Slice (row cfg data) 1341 1347 :=
  horizontal cfg data 1341 6 (by decide +kernel)

theorem lower1341 : Slice (lower data) 1341 1347 :=
  high data 1341 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
