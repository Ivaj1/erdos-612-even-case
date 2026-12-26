import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2046 : Slice (row cfg data) 2046 2051 :=
  horizontal cfg data 2046 5 (by decide +kernel)

theorem lower2046 : Slice (lower data) 2046 2051 :=
  high data 2046 5 (by decide +kernel)

theorem h2051 : Slice (row cfg data) 2051 2056 :=
  horizontal cfg data 2051 5 (by decide +kernel)

theorem lower2051 : Slice (lower data) 2051 2056 :=
  high data 2051 5 (by decide +kernel)

theorem h2056 : Slice (row cfg data) 2056 2061 :=
  horizontal cfg data 2056 5 (by decide +kernel)

theorem lower2056 : Slice (lower data) 2056 2061 :=
  high data 2056 5 (by decide +kernel)

theorem h2061 : Slice (row cfg data) 2061 2066 :=
  horizontal cfg data 2061 5 (by decide +kernel)

theorem lower2061 : Slice (lower data) 2061 2066 :=
  high data 2061 5 (by decide +kernel)

theorem h2066 : Slice (row cfg data) 2066 2071 :=
  horizontal cfg data 2066 5 (by decide +kernel)

theorem lower2066 : Slice (lower data) 2066 2071 :=
  high data 2066 5 (by decide +kernel)

theorem h2071 : Slice (row cfg data) 2071 2076 :=
  horizontal cfg data 2071 5 (by decide +kernel)

theorem lower2071 : Slice (lower data) 2071 2076 :=
  high data 2071 5 (by decide +kernel)

theorem h2076 : Slice (row cfg data) 2076 2081 :=
  horizontal cfg data 2076 5 (by decide +kernel)

theorem lower2076 : Slice (lower data) 2076 2081 :=
  high data 2076 5 (by decide +kernel)

theorem h2081 : Slice (row cfg data) 2081 2085 :=
  horizontal cfg data 2081 4 (by decide +kernel)

theorem lower2081 : Slice (lower data) 2081 2085 :=
  high data 2081 4 (by decide +kernel)

theorem h2085 : Slice (row cfg data) 2085 2089 :=
  horizontal cfg data 2085 4 (by decide +kernel)

theorem lower2085 : Slice (lower data) 2085 2089 :=
  high data 2085 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
