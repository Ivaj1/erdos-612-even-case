import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h949 : Slice (row cfg data) 949 955 :=
  horizontal cfg data 949 6 (by decide +kernel)

theorem h955 : Slice (row cfg data) 955 961 :=
  horizontal cfg data 955 6 (by decide +kernel)

theorem h961 : Slice (row cfg data) 961 967 :=
  horizontal cfg data 961 6 (by decide +kernel)

theorem h967 : Slice (row cfg data) 967 973 :=
  horizontal cfg data 967 6 (by decide +kernel)

theorem h973 : Slice (row cfg data) 973 979 :=
  horizontal cfg data 973 6 (by decide +kernel)

theorem h979 : Slice (row cfg data) 979 985 :=
  horizontal cfg data 979 6 (by decide +kernel)

theorem h985 : Slice (row cfg data) 985 991 :=
  horizontal cfg data 985 6 (by decide +kernel)

theorem h991 : Slice (row cfg data) 991 998 :=
  horizontal cfg data 991 7 (by decide +kernel)

theorem h998 : Slice (row cfg data) 998 1005 :=
  horizontal cfg data 998 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
