import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2122 : Slice (row cfg data) 2122 2125 :=
  horizontal cfg data 2122 3 (by decide +kernel)

theorem lower2122 : Slice (lower data) 2122 2125 :=
  high data 2122 3 (by decide +kernel)

theorem h2125 : Slice (row cfg data) 2125 2128 :=
  horizontal cfg data 2125 3 (by decide +kernel)

theorem lower2125 : Slice (lower data) 2125 2128 :=
  high data 2125 3 (by decide +kernel)

theorem h2128 : Slice (row cfg data) 2128 2131 :=
  horizontal cfg data 2128 3 (by decide +kernel)

theorem lower2128 : Slice (lower data) 2128 2131 :=
  high data 2128 3 (by decide +kernel)

theorem h2131 : Slice (row cfg data) 2131 2134 :=
  horizontal cfg data 2131 3 (by decide +kernel)

theorem lower2131 : Slice (lower data) 2131 2134 :=
  high data 2131 3 (by decide +kernel)

theorem h2134 : Slice (row cfg data) 2134 2137 :=
  horizontal cfg data 2134 3 (by decide +kernel)

theorem lower2134 : Slice (lower data) 2134 2137 :=
  high data 2134 3 (by decide +kernel)

theorem h2137 : Slice (row cfg data) 2137 2140 :=
  horizontal cfg data 2137 3 (by decide +kernel)

theorem lower2137 : Slice (lower data) 2137 2140 :=
  high data 2137 3 (by decide +kernel)

theorem h2140 : Slice (row cfg data) 2140 2143 :=
  horizontal cfg data 2140 3 (by decide +kernel)

theorem lower2140 : Slice (lower data) 2140 2143 :=
  high data 2140 3 (by decide +kernel)

theorem h2143 : Slice (row cfg data) 2143 2146 :=
  horizontal cfg data 2143 3 (by decide +kernel)

theorem lower2143 : Slice (lower data) 2143 2146 :=
  high data 2143 3 (by decide +kernel)

theorem h2146 : Slice (row cfg data) 2146 2149 :=
  horizontal cfg data 2146 3 (by decide +kernel)

theorem lower2146 : Slice (lower data) 2146 2149 :=
  high data 2146 3 (by decide +kernel)

theorem h2149 : Slice (row cfg data) 2149 2152 :=
  horizontal cfg data 2149 3 (by decide +kernel)

theorem lower2149 : Slice (lower data) 2149 2152 :=
  high data 2149 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
