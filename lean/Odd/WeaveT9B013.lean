import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h173 : Slice (row cfg data) 173 175 :=
  horizontal cfg data 173 2 (by decide +kernel)

theorem h175 : Slice (row cfg data) 175 177 :=
  horizontal cfg data 175 2 (by decide +kernel)

theorem h177 : Slice (row cfg data) 177 179 :=
  horizontal cfg data 177 2 (by decide +kernel)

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

end E612.Odd.Weave.T9
