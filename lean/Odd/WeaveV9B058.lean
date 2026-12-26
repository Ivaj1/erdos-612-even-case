import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2089 : Slice (row cfg data) 2089 2093 :=
  horizontal cfg data 2089 4 (by decide +kernel)

theorem lower2089 : Slice (lower data) 2089 2093 :=
  high data 2089 4 (by decide +kernel)

theorem h2093 : Slice (row cfg data) 2093 2097 :=
  horizontal cfg data 2093 4 (by decide +kernel)

theorem lower2093 : Slice (lower data) 2093 2097 :=
  high data 2093 4 (by decide +kernel)

theorem h2097 : Slice (row cfg data) 2097 2101 :=
  horizontal cfg data 2097 4 (by decide +kernel)

theorem lower2097 : Slice (lower data) 2097 2101 :=
  high data 2097 4 (by decide +kernel)

theorem h2101 : Slice (row cfg data) 2101 2104 :=
  horizontal cfg data 2101 3 (by decide +kernel)

theorem lower2101 : Slice (lower data) 2101 2104 :=
  high data 2101 3 (by decide +kernel)

theorem h2104 : Slice (row cfg data) 2104 2107 :=
  horizontal cfg data 2104 3 (by decide +kernel)

theorem lower2104 : Slice (lower data) 2104 2107 :=
  high data 2104 3 (by decide +kernel)

theorem h2107 : Slice (row cfg data) 2107 2110 :=
  horizontal cfg data 2107 3 (by decide +kernel)

theorem lower2107 : Slice (lower data) 2107 2110 :=
  high data 2107 3 (by decide +kernel)

theorem h2110 : Slice (row cfg data) 2110 2113 :=
  horizontal cfg data 2110 3 (by decide +kernel)

theorem lower2110 : Slice (lower data) 2110 2113 :=
  high data 2110 3 (by decide +kernel)

theorem h2113 : Slice (row cfg data) 2113 2116 :=
  horizontal cfg data 2113 3 (by decide +kernel)

theorem lower2113 : Slice (lower data) 2113 2116 :=
  high data 2113 3 (by decide +kernel)

theorem h2116 : Slice (row cfg data) 2116 2119 :=
  horizontal cfg data 2116 3 (by decide +kernel)

theorem lower2116 : Slice (lower data) 2116 2119 :=
  high data 2116 3 (by decide +kernel)

theorem h2119 : Slice (row cfg data) 2119 2122 :=
  horizontal cfg data 2119 3 (by decide +kernel)

theorem lower2119 : Slice (lower data) 2119 2122 :=
  high data 2119 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
