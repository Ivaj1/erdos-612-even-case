import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1046 : Slice (row cfg data) 1046 1051 :=
  horizontal cfg data 1046 5 (by decide +kernel)

theorem lower1046 : Slice (lower data) 1046 1051 :=
  high data 1046 5 (by decide +kernel)

theorem h1051 : Slice (row cfg data) 1051 1056 :=
  horizontal cfg data 1051 5 (by decide +kernel)

theorem lower1051 : Slice (lower data) 1051 1056 :=
  high data 1051 5 (by decide +kernel)

theorem h1056 : Slice (row cfg data) 1056 1061 :=
  horizontal cfg data 1056 5 (by decide +kernel)

theorem lower1056 : Slice (lower data) 1056 1061 :=
  high data 1056 5 (by decide +kernel)

theorem h1061 : Slice (row cfg data) 1061 1066 :=
  horizontal cfg data 1061 5 (by decide +kernel)

theorem lower1061 : Slice (lower data) 1061 1066 :=
  high data 1061 5 (by decide +kernel)

theorem h1066 : Slice (row cfg data) 1066 1071 :=
  horizontal cfg data 1066 5 (by decide +kernel)

theorem lower1066 : Slice (lower data) 1066 1071 :=
  high data 1066 5 (by decide +kernel)

theorem h1071 : Slice (row cfg data) 1071 1076 :=
  horizontal cfg data 1071 5 (by decide +kernel)

theorem lower1071 : Slice (lower data) 1071 1076 :=
  high data 1071 5 (by decide +kernel)

theorem h1076 : Slice (row cfg data) 1076 1081 :=
  horizontal cfg data 1076 5 (by decide +kernel)

theorem lower1076 : Slice (lower data) 1076 1081 :=
  high data 1076 5 (by decide +kernel)

theorem h1081 : Slice (row cfg data) 1081 1086 :=
  horizontal cfg data 1081 5 (by decide +kernel)

theorem lower1081 : Slice (lower data) 1081 1086 :=
  high data 1081 5 (by decide +kernel)

theorem h1086 : Slice (row cfg data) 1086 1091 :=
  horizontal cfg data 1086 5 (by decide +kernel)

theorem lower1086 : Slice (lower data) 1086 1091 :=
  high data 1086 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
