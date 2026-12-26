import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h179 : Slice (row cfg data) 179 181 :=
  horizontal cfg data 179 2 (by decide +kernel)

theorem h181 : Slice (row cfg data) 181 183 :=
  horizontal cfg data 181 2 (by decide +kernel)

theorem h183 : Slice (row cfg data) 183 185 :=
  horizontal cfg data 183 2 (by decide +kernel)

theorem h185 : Slice (row cfg data) 185 187 :=
  horizontal cfg data 185 2 (by decide +kernel)

theorem h187 : Slice (row cfg data) 187 189 :=
  horizontal cfg data 187 2 (by decide +kernel)

theorem h189 : Slice (row cfg data) 189 191 :=
  horizontal cfg data 189 2 (by decide +kernel)

theorem h191 : Slice (row cfg data) 191 193 :=
  horizontal cfg data 191 2 (by decide +kernel)

theorem h193 : Slice (row cfg data) 193 195 :=
  horizontal cfg data 193 2 (by decide +kernel)

theorem h195 : Slice (row cfg data) 195 197 :=
  horizontal cfg data 195 2 (by decide +kernel)

theorem h197 : Slice (row cfg data) 197 199 :=
  horizontal cfg data 197 2 (by decide +kernel)

theorem h199 : Slice (row cfg data) 199 201 :=
  horizontal cfg data 199 2 (by decide +kernel)

theorem h201 : Slice (row cfg data) 201 203 :=
  horizontal cfg data 201 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
