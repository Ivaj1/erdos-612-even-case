import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2264 : Slice (row cfg data) 2264 2270 :=
  horizontal cfg data 2264 6 (by decide +kernel)

theorem lower2264 : Slice (lower data) 2264 2270 :=
  high data 2264 6 (by decide +kernel)

theorem h2270 : Slice (row cfg data) 2270 2279 :=
  horizontal cfg data 2270 9 (by decide +kernel)

theorem lower2270 : Slice (lower data) 2270 2279 :=
  high data 2270 9 (by decide +kernel)

theorem h2279 : Slice (row cfg data) 2279 2289 :=
  horizontal cfg data 2279 10 (by decide +kernel)

theorem lower2279 : Slice (lower data) 2279 2289 :=
  high data 2279 10 (by decide +kernel)

theorem h2289 : Slice (row cfg data) 2289 2302 :=
  horizontal cfg data 2289 13 (by decide +kernel)

theorem lower2289 : Slice (lower data) 2289 2302 :=
  high data 2289 13 (by decide +kernel)

theorem h2302 : Slice (row cfg data) 2302 2318 :=
  horizontal cfg data 2302 16 (by decide +kernel)

theorem lower2302 : Slice (lower data) 2302 2318 :=
  high data 2302 16 (by decide +kernel)

theorem h2318 : Slice (row cfg data) 2318 2338 :=
  horizontal cfg data 2318 20 (by decide +kernel)

theorem lower2318 : Slice (lower data) 2318 2338 :=
  high data 2318 20 (by decide +kernel)

theorem h2338 : Slice (row cfg data) 2338 2361 :=
  horizontal cfg data 2338 23 (by decide +kernel)

theorem lower2338 : Slice (lower data) 2338 2361 :=
  high data 2338 23 (by decide +kernel)

theorem h2361 : Slice (row cfg data) 2361 2397 :=
  horizontal cfg data 2361 36 (by decide +kernel)

theorem lower2361 : Slice (lower data) 2361 2397 :=
  high data 2361 36 (by decide +kernel)

theorem h2397 : Slice (row cfg data) 2397 2438 :=
  horizontal cfg data 2397 41 (by decide +kernel)

theorem lower2397 : Slice (lower data) 2397 2438 :=
  high data 2397 41 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
