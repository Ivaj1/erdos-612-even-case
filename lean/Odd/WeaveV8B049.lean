import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1930 : Slice (row cfg data) 1930 1939 :=
  horizontal cfg data 1930 9 (by decide +kernel)

theorem h1939 : Slice (row cfg data) 1939 1948 :=
  horizontal cfg data 1939 9 (by decide +kernel)

theorem h1948 : Slice (row cfg data) 1948 1957 :=
  horizontal cfg data 1948 9 (by decide +kernel)

theorem h1957 : Slice (row cfg data) 1957 1966 :=
  horizontal cfg data 1957 9 (by decide +kernel)

theorem h1966 : Slice (row cfg data) 1966 1974 :=
  horizontal cfg data 1966 8 (by decide +kernel)

theorem h1974 : Slice (row cfg data) 1974 1982 :=
  horizontal cfg data 1974 8 (by decide +kernel)

theorem h1982 : Slice (row cfg data) 1982 1989 :=
  horizontal cfg data 1982 7 (by decide +kernel)

theorem h1989 : Slice (row cfg data) 1989 1996 :=
  horizontal cfg data 1989 7 (by decide +kernel)

theorem h1996 : Slice (row cfg data) 1996 2002 :=
  horizontal cfg data 1996 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
