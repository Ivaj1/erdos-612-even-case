import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h151 : Slice (row cfg data) 151 153 :=
  horizontal cfg data 151 2 (by decide +kernel)

theorem h153 : Slice (row cfg data) 153 155 :=
  horizontal cfg data 153 2 (by decide +kernel)

theorem h155 : Slice (row cfg data) 155 157 :=
  horizontal cfg data 155 2 (by decide +kernel)

theorem h157 : Slice (row cfg data) 157 159 :=
  horizontal cfg data 157 2 (by decide +kernel)

theorem h159 : Slice (row cfg data) 159 161 :=
  horizontal cfg data 159 2 (by decide +kernel)

theorem h161 : Slice (row cfg data) 161 163 :=
  horizontal cfg data 161 2 (by decide +kernel)

theorem h163 : Slice (row cfg data) 163 165 :=
  horizontal cfg data 163 2 (by decide +kernel)

theorem h165 : Slice (row cfg data) 165 167 :=
  horizontal cfg data 165 2 (by decide +kernel)

theorem h167 : Slice (row cfg data) 167 169 :=
  horizontal cfg data 167 2 (by decide +kernel)

theorem h169 : Slice (row cfg data) 169 171 :=
  horizontal cfg data 169 2 (by decide +kernel)

theorem h171 : Slice (row cfg data) 171 173 :=
  horizontal cfg data 171 2 (by decide +kernel)

end E612.Odd.Weave.T9
