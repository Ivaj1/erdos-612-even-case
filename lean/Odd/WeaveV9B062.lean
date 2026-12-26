import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2208 : Slice (row cfg data) 2208 2211 :=
  horizontal cfg data 2208 3 (by decide +kernel)

theorem lower2208 : Slice (lower data) 2208 2211 :=
  high data 2208 3 (by decide +kernel)

theorem h2211 : Slice (row cfg data) 2211 2214 :=
  horizontal cfg data 2211 3 (by decide +kernel)

theorem lower2211 : Slice (lower data) 2211 2214 :=
  high data 2211 3 (by decide +kernel)

theorem h2214 : Slice (row cfg data) 2214 2217 :=
  horizontal cfg data 2214 3 (by decide +kernel)

theorem lower2214 : Slice (lower data) 2214 2217 :=
  high data 2214 3 (by decide +kernel)

theorem h2217 : Slice (row cfg data) 2217 2220 :=
  horizontal cfg data 2217 3 (by decide +kernel)

theorem lower2217 : Slice (lower data) 2217 2220 :=
  high data 2217 3 (by decide +kernel)

theorem h2220 : Slice (row cfg data) 2220 2223 :=
  horizontal cfg data 2220 3 (by decide +kernel)

theorem lower2220 : Slice (lower data) 2220 2223 :=
  high data 2220 3 (by decide +kernel)

theorem h2223 : Slice (row cfg data) 2223 2226 :=
  horizontal cfg data 2223 3 (by decide +kernel)

theorem lower2223 : Slice (lower data) 2223 2226 :=
  high data 2223 3 (by decide +kernel)

theorem h2226 : Slice (row cfg data) 2226 2228 :=
  horizontal cfg data 2226 2 (by decide +kernel)

theorem lower2226 : Slice (lower data) 2226 2228 :=
  high data 2226 2 (by decide +kernel)

theorem h2228 : Slice (row cfg data) 2228 2230 :=
  horizontal cfg data 2228 2 (by decide +kernel)

theorem lower2228 : Slice (lower data) 2228 2230 :=
  high data 2228 2 (by decide +kernel)

theorem h2230 : Slice (row cfg data) 2230 2232 :=
  horizontal cfg data 2230 2 (by decide +kernel)

theorem lower2230 : Slice (lower data) 2230 2232 :=
  high data 2230 2 (by decide +kernel)

theorem h2232 : Slice (row cfg data) 2232 2234 :=
  horizontal cfg data 2232 2 (by decide +kernel)

theorem lower2232 : Slice (lower data) 2232 2234 :=
  high data 2232 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
