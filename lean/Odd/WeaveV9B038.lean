import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1001 : Slice (row cfg data) 1001 1006 :=
  horizontal cfg data 1001 5 (by decide +kernel)

theorem lower1001 : Slice (lower data) 1001 1006 :=
  high data 1001 5 (by decide +kernel)

theorem h1006 : Slice (row cfg data) 1006 1011 :=
  horizontal cfg data 1006 5 (by decide +kernel)

theorem lower1006 : Slice (lower data) 1006 1011 :=
  high data 1006 5 (by decide +kernel)

theorem h1011 : Slice (row cfg data) 1011 1016 :=
  horizontal cfg data 1011 5 (by decide +kernel)

theorem lower1011 : Slice (lower data) 1011 1016 :=
  high data 1011 5 (by decide +kernel)

theorem h1016 : Slice (row cfg data) 1016 1021 :=
  horizontal cfg data 1016 5 (by decide +kernel)

theorem lower1016 : Slice (lower data) 1016 1021 :=
  high data 1016 5 (by decide +kernel)

theorem h1021 : Slice (row cfg data) 1021 1026 :=
  horizontal cfg data 1021 5 (by decide +kernel)

theorem lower1021 : Slice (lower data) 1021 1026 :=
  high data 1021 5 (by decide +kernel)

theorem h1026 : Slice (row cfg data) 1026 1031 :=
  horizontal cfg data 1026 5 (by decide +kernel)

theorem lower1026 : Slice (lower data) 1026 1031 :=
  high data 1026 5 (by decide +kernel)

theorem h1031 : Slice (row cfg data) 1031 1036 :=
  horizontal cfg data 1031 5 (by decide +kernel)

theorem lower1031 : Slice (lower data) 1031 1036 :=
  high data 1031 5 (by decide +kernel)

theorem h1036 : Slice (row cfg data) 1036 1041 :=
  horizontal cfg data 1036 5 (by decide +kernel)

theorem lower1036 : Slice (lower data) 1036 1041 :=
  high data 1036 5 (by decide +kernel)

theorem h1041 : Slice (row cfg data) 1041 1046 :=
  horizontal cfg data 1041 5 (by decide +kernel)

theorem lower1041 : Slice (lower data) 1041 1046 :=
  high data 1041 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
