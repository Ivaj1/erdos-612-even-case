import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2182 : Slice (row cfg data) 2182 2185 :=
  horizontal cfg data 2182 3 (by decide +kernel)

theorem lower2182 : Slice (lower data) 2182 2185 :=
  high data 2182 3 (by decide +kernel)

theorem h2185 : Slice (row cfg data) 2185 2188 :=
  horizontal cfg data 2185 3 (by decide +kernel)

theorem lower2185 : Slice (lower data) 2185 2188 :=
  high data 2185 3 (by decide +kernel)

theorem h2188 : Slice (row cfg data) 2188 2191 :=
  horizontal cfg data 2188 3 (by decide +kernel)

theorem lower2188 : Slice (lower data) 2188 2191 :=
  high data 2188 3 (by decide +kernel)

theorem h2191 : Slice (row cfg data) 2191 2193 :=
  horizontal cfg data 2191 2 (by decide +kernel)

theorem lower2191 : Slice (lower data) 2191 2193 :=
  high data 2191 2 (by decide +kernel)

theorem h2193 : Slice (row cfg data) 2193 2195 :=
  horizontal cfg data 2193 2 (by decide +kernel)

theorem lower2193 : Slice (lower data) 2193 2195 :=
  high data 2193 2 (by decide +kernel)

theorem h2195 : Slice (row cfg data) 2195 2198 :=
  horizontal cfg data 2195 3 (by decide +kernel)

theorem lower2195 : Slice (lower data) 2195 2198 :=
  high data 2195 3 (by decide +kernel)

theorem h2198 : Slice (row cfg data) 2198 2201 :=
  horizontal cfg data 2198 3 (by decide +kernel)

theorem lower2198 : Slice (lower data) 2198 2201 :=
  high data 2198 3 (by decide +kernel)

theorem h2201 : Slice (row cfg data) 2201 2203 :=
  horizontal cfg data 2201 2 (by decide +kernel)

theorem lower2201 : Slice (lower data) 2201 2203 :=
  high data 2201 2 (by decide +kernel)

theorem h2203 : Slice (row cfg data) 2203 2205 :=
  horizontal cfg data 2203 2 (by decide +kernel)

theorem lower2203 : Slice (lower data) 2203 2205 :=
  high data 2203 2 (by decide +kernel)

theorem h2205 : Slice (row cfg data) 2205 2208 :=
  horizontal cfg data 2205 3 (by decide +kernel)

theorem lower2205 : Slice (lower data) 2205 2208 :=
  high data 2205 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
