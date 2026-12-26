import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1186 : Slice (row cfg data) 1186 1191 :=
  horizontal cfg data 1186 5 (by decide +kernel)

theorem h1191 : Slice (row cfg data) 1191 1197 :=
  horizontal cfg data 1191 6 (by decide +kernel)

theorem h1197 : Slice (row cfg data) 1197 1203 :=
  horizontal cfg data 1197 6 (by decide +kernel)

theorem h1203 : Slice (row cfg data) 1203 1209 :=
  horizontal cfg data 1203 6 (by decide +kernel)

theorem h1209 : Slice (row cfg data) 1209 1215 :=
  horizontal cfg data 1209 6 (by decide +kernel)

theorem h1215 : Slice (row cfg data) 1215 1221 :=
  horizontal cfg data 1215 6 (by decide +kernel)

theorem h1221 : Slice (row cfg data) 1221 1227 :=
  horizontal cfg data 1221 6 (by decide +kernel)

theorem h1227 : Slice (row cfg data) 1227 1233 :=
  horizontal cfg data 1227 6 (by decide +kernel)

theorem h1233 : Slice (row cfg data) 1233 1239 :=
  horizontal cfg data 1233 6 (by decide +kernel)

end E612.Odd.Weave.T9
