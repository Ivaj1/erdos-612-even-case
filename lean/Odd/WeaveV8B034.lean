import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h889 : Slice (row cfg data) 889 895 :=
  horizontal cfg data 889 6 (by decide +kernel)

theorem h895 : Slice (row cfg data) 895 901 :=
  horizontal cfg data 895 6 (by decide +kernel)

theorem h901 : Slice (row cfg data) 901 907 :=
  horizontal cfg data 901 6 (by decide +kernel)

theorem h907 : Slice (row cfg data) 907 913 :=
  horizontal cfg data 907 6 (by decide +kernel)

theorem h913 : Slice (row cfg data) 913 919 :=
  horizontal cfg data 913 6 (by decide +kernel)

theorem h919 : Slice (row cfg data) 919 925 :=
  horizontal cfg data 919 6 (by decide +kernel)

theorem h925 : Slice (row cfg data) 925 931 :=
  horizontal cfg data 925 6 (by decide +kernel)

theorem h931 : Slice (row cfg data) 931 937 :=
  horizontal cfg data 931 6 (by decide +kernel)

theorem h937 : Slice (row cfg data) 937 943 :=
  horizontal cfg data 937 6 (by decide +kernel)

theorem h943 : Slice (row cfg data) 943 949 :=
  horizontal cfg data 943 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
