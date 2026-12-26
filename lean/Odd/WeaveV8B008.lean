import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h106 : Slice (row cfg data) 106 107 :=
  horizontal cfg data 106 1 (by decide +kernel)

theorem h107 : Slice (row cfg data) 107 108 :=
  horizontal cfg data 107 1 (by decide +kernel)

theorem h108 : Slice (row cfg data) 108 109 :=
  horizontal cfg data 108 1 (by decide +kernel)

theorem h109 : Slice (row cfg data) 109 110 :=
  horizontal cfg data 109 1 (by decide +kernel)

theorem h110 : Slice (row cfg data) 110 111 :=
  horizontal cfg data 110 1 (by decide +kernel)

theorem h111 : Slice (row cfg data) 111 112 :=
  horizontal cfg data 111 1 (by decide +kernel)

theorem h112 : Slice (row cfg data) 112 113 :=
  horizontal cfg data 112 1 (by decide +kernel)

theorem h113 : Slice (row cfg data) 113 114 :=
  horizontal cfg data 113 1 (by decide +kernel)

theorem h114 : Slice (row cfg data) 114 115 :=
  horizontal cfg data 114 1 (by decide +kernel)

theorem h115 : Slice (row cfg data) 115 116 :=
  horizontal cfg data 115 1 (by decide +kernel)

theorem h116 : Slice (row cfg data) 116 117 :=
  horizontal cfg data 116 1 (by decide +kernel)

theorem h117 : Slice (row cfg data) 117 118 :=
  horizontal cfg data 117 1 (by decide +kernel)

theorem h118 : Slice (row cfg data) 118 119 :=
  horizontal cfg data 118 1 (by decide +kernel)

theorem h119 : Slice (row cfg data) 119 120 :=
  horizontal cfg data 119 1 (by decide +kernel)

theorem h120 : Slice (row cfg data) 120 121 :=
  horizontal cfg data 120 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
