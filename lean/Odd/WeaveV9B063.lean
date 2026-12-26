import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2234 : Slice (row cfg data) 2234 2236 :=
  horizontal cfg data 2234 2 (by decide +kernel)

theorem lower2234 : Slice (lower data) 2234 2236 :=
  high data 2234 2 (by decide +kernel)

theorem h2236 : Slice (row cfg data) 2236 2238 :=
  horizontal cfg data 2236 2 (by decide +kernel)

theorem lower2236 : Slice (lower data) 2236 2238 :=
  high data 2236 2 (by decide +kernel)

theorem h2238 : Slice (row cfg data) 2238 2240 :=
  horizontal cfg data 2238 2 (by decide +kernel)

theorem lower2238 : Slice (lower data) 2238 2240 :=
  high data 2238 2 (by decide +kernel)

theorem h2240 : Slice (row cfg data) 2240 2243 :=
  horizontal cfg data 2240 3 (by decide +kernel)

theorem lower2240 : Slice (lower data) 2240 2243 :=
  high data 2240 3 (by decide +kernel)

theorem h2243 : Slice (row cfg data) 2243 2246 :=
  horizontal cfg data 2243 3 (by decide +kernel)

theorem lower2243 : Slice (lower data) 2243 2246 :=
  high data 2243 3 (by decide +kernel)

theorem h2246 : Slice (row cfg data) 2246 2249 :=
  horizontal cfg data 2246 3 (by decide +kernel)

theorem lower2246 : Slice (lower data) 2246 2249 :=
  high data 2246 3 (by decide +kernel)

theorem h2249 : Slice (row cfg data) 2249 2252 :=
  horizontal cfg data 2249 3 (by decide +kernel)

theorem lower2249 : Slice (lower data) 2249 2252 :=
  high data 2249 3 (by decide +kernel)

theorem h2252 : Slice (row cfg data) 2252 2255 :=
  horizontal cfg data 2252 3 (by decide +kernel)

theorem lower2252 : Slice (lower data) 2252 2255 :=
  high data 2252 3 (by decide +kernel)

theorem h2255 : Slice (row cfg data) 2255 2259 :=
  horizontal cfg data 2255 4 (by decide +kernel)

theorem lower2255 : Slice (lower data) 2255 2259 :=
  high data 2255 4 (by decide +kernel)

theorem h2259 : Slice (row cfg data) 2259 2264 :=
  horizontal cfg data 2259 5 (by decide +kernel)

theorem lower2259 : Slice (lower data) 2259 2264 :=
  high data 2259 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
