import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1136 : Slice (row cfg data) 1136 1141 :=
  horizontal cfg data 1136 5 (by decide +kernel)

theorem lower1136 : Slice (lower data) 1136 1141 :=
  high data 1136 5 (by decide +kernel)

theorem h1141 : Slice (row cfg data) 1141 1146 :=
  horizontal cfg data 1141 5 (by decide +kernel)

theorem lower1141 : Slice (lower data) 1141 1146 :=
  high data 1141 5 (by decide +kernel)

theorem h1146 : Slice (row cfg data) 1146 1151 :=
  horizontal cfg data 1146 5 (by decide +kernel)

theorem lower1146 : Slice (lower data) 1146 1151 :=
  high data 1146 5 (by decide +kernel)

theorem h1151 : Slice (row cfg data) 1151 1156 :=
  horizontal cfg data 1151 5 (by decide +kernel)

theorem lower1151 : Slice (lower data) 1151 1156 :=
  high data 1151 5 (by decide +kernel)

theorem h1156 : Slice (row cfg data) 1156 1161 :=
  horizontal cfg data 1156 5 (by decide +kernel)

theorem lower1156 : Slice (lower data) 1156 1161 :=
  high data 1156 5 (by decide +kernel)

theorem h1161 : Slice (row cfg data) 1161 1166 :=
  horizontal cfg data 1161 5 (by decide +kernel)

theorem lower1161 : Slice (lower data) 1161 1166 :=
  high data 1161 5 (by decide +kernel)

theorem h1166 : Slice (row cfg data) 1166 1171 :=
  horizontal cfg data 1166 5 (by decide +kernel)

theorem lower1166 : Slice (lower data) 1166 1171 :=
  high data 1166 5 (by decide +kernel)

theorem h1171 : Slice (row cfg data) 1171 1176 :=
  horizontal cfg data 1171 5 (by decide +kernel)

theorem lower1171 : Slice (lower data) 1171 1176 :=
  high data 1171 5 (by decide +kernel)

theorem h1176 : Slice (row cfg data) 1176 1181 :=
  horizontal cfg data 1176 5 (by decide +kernel)

theorem lower1176 : Slice (lower data) 1176 1181 :=
  high data 1176 5 (by decide +kernel)

theorem h1181 : Slice (row cfg data) 1181 1186 :=
  horizontal cfg data 1181 5 (by decide +kernel)

theorem lower1181 : Slice (lower data) 1181 1186 :=
  high data 1181 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
