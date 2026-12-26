import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1186 : Slice (row cfg data) 1186 1191 :=
  horizontal cfg data 1186 5 (by decide +kernel)

theorem lower1186 : Slice (lower data) 1186 1191 :=
  high data 1186 5 (by decide +kernel)

theorem h1191 : Slice (row cfg data) 1191 1197 :=
  horizontal cfg data 1191 6 (by decide +kernel)

theorem lower1191 : Slice (lower data) 1191 1197 :=
  high data 1191 6 (by decide +kernel)

theorem h1197 : Slice (row cfg data) 1197 1203 :=
  horizontal cfg data 1197 6 (by decide +kernel)

theorem lower1197 : Slice (lower data) 1197 1203 :=
  high data 1197 6 (by decide +kernel)

theorem h1203 : Slice (row cfg data) 1203 1209 :=
  horizontal cfg data 1203 6 (by decide +kernel)

theorem lower1203 : Slice (lower data) 1203 1209 :=
  high data 1203 6 (by decide +kernel)

theorem h1209 : Slice (row cfg data) 1209 1215 :=
  horizontal cfg data 1209 6 (by decide +kernel)

theorem lower1209 : Slice (lower data) 1209 1215 :=
  high data 1209 6 (by decide +kernel)

theorem h1215 : Slice (row cfg data) 1215 1221 :=
  horizontal cfg data 1215 6 (by decide +kernel)

theorem lower1215 : Slice (lower data) 1215 1221 :=
  high data 1215 6 (by decide +kernel)

theorem h1221 : Slice (row cfg data) 1221 1227 :=
  horizontal cfg data 1221 6 (by decide +kernel)

theorem lower1221 : Slice (lower data) 1221 1227 :=
  high data 1221 6 (by decide +kernel)

theorem h1227 : Slice (row cfg data) 1227 1233 :=
  horizontal cfg data 1227 6 (by decide +kernel)

theorem lower1227 : Slice (lower data) 1227 1233 :=
  high data 1227 6 (by decide +kernel)

theorem h1233 : Slice (row cfg data) 1233 1239 :=
  horizontal cfg data 1233 6 (by decide +kernel)

theorem lower1233 : Slice (lower data) 1233 1239 :=
  high data 1233 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
