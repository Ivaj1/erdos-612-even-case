import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2152 : Slice (row cfg data) 2152 2155 :=
  horizontal cfg data 2152 3 (by decide +kernel)

theorem lower2152 : Slice (lower data) 2152 2155 :=
  high data 2152 3 (by decide +kernel)

theorem h2155 : Slice (row cfg data) 2155 2158 :=
  horizontal cfg data 2155 3 (by decide +kernel)

theorem lower2155 : Slice (lower data) 2155 2158 :=
  high data 2155 3 (by decide +kernel)

theorem h2158 : Slice (row cfg data) 2158 2161 :=
  horizontal cfg data 2158 3 (by decide +kernel)

theorem lower2158 : Slice (lower data) 2158 2161 :=
  high data 2158 3 (by decide +kernel)

theorem h2161 : Slice (row cfg data) 2161 2164 :=
  horizontal cfg data 2161 3 (by decide +kernel)

theorem lower2161 : Slice (lower data) 2161 2164 :=
  high data 2161 3 (by decide +kernel)

theorem h2164 : Slice (row cfg data) 2164 2167 :=
  horizontal cfg data 2164 3 (by decide +kernel)

theorem lower2164 : Slice (lower data) 2164 2167 :=
  high data 2164 3 (by decide +kernel)

theorem h2167 : Slice (row cfg data) 2167 2170 :=
  horizontal cfg data 2167 3 (by decide +kernel)

theorem lower2167 : Slice (lower data) 2167 2170 :=
  high data 2167 3 (by decide +kernel)

theorem h2170 : Slice (row cfg data) 2170 2173 :=
  horizontal cfg data 2170 3 (by decide +kernel)

theorem lower2170 : Slice (lower data) 2170 2173 :=
  high data 2170 3 (by decide +kernel)

theorem h2173 : Slice (row cfg data) 2173 2176 :=
  horizontal cfg data 2173 3 (by decide +kernel)

theorem lower2173 : Slice (lower data) 2173 2176 :=
  high data 2173 3 (by decide +kernel)

theorem h2176 : Slice (row cfg data) 2176 2179 :=
  horizontal cfg data 2176 3 (by decide +kernel)

theorem lower2176 : Slice (lower data) 2176 2179 :=
  high data 2176 3 (by decide +kernel)

theorem h2179 : Slice (row cfg data) 2179 2182 :=
  horizontal cfg data 2179 3 (by decide +kernel)

theorem lower2179 : Slice (lower data) 2179 2182 :=
  high data 2179 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
