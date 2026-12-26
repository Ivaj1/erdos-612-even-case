import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1239 : Slice (row cfg data) 1239 1245 :=
  horizontal cfg data 1239 6 (by decide +kernel)

theorem lower1239 : Slice (lower data) 1239 1245 :=
  high data 1239 6 (by decide +kernel)

theorem h1245 : Slice (row cfg data) 1245 1251 :=
  horizontal cfg data 1245 6 (by decide +kernel)

theorem lower1245 : Slice (lower data) 1245 1251 :=
  high data 1245 6 (by decide +kernel)

theorem h1251 : Slice (row cfg data) 1251 1257 :=
  horizontal cfg data 1251 6 (by decide +kernel)

theorem lower1251 : Slice (lower data) 1251 1257 :=
  high data 1251 6 (by decide +kernel)

theorem h1257 : Slice (row cfg data) 1257 1263 :=
  horizontal cfg data 1257 6 (by decide +kernel)

theorem lower1257 : Slice (lower data) 1257 1263 :=
  high data 1257 6 (by decide +kernel)

theorem h1263 : Slice (row cfg data) 1263 1269 :=
  horizontal cfg data 1263 6 (by decide +kernel)

theorem lower1263 : Slice (lower data) 1263 1269 :=
  high data 1263 6 (by decide +kernel)

theorem h1269 : Slice (row cfg data) 1269 1275 :=
  horizontal cfg data 1269 6 (by decide +kernel)

theorem lower1269 : Slice (lower data) 1269 1275 :=
  high data 1269 6 (by decide +kernel)

theorem h1275 : Slice (row cfg data) 1275 1281 :=
  horizontal cfg data 1275 6 (by decide +kernel)

theorem lower1275 : Slice (lower data) 1275 1281 :=
  high data 1275 6 (by decide +kernel)

theorem h1281 : Slice (row cfg data) 1281 1287 :=
  horizontal cfg data 1281 6 (by decide +kernel)

theorem lower1281 : Slice (lower data) 1281 1287 :=
  high data 1281 6 (by decide +kernel)

theorem h1287 : Slice (row cfg data) 1287 1293 :=
  horizontal cfg data 1287 6 (by decide +kernel)

theorem lower1287 : Slice (lower data) 1287 1293 :=
  high data 1287 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
