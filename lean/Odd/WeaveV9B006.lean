import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h59 : Slice (row cfg data) 59 60 :=
  horizontal cfg data 59 1 (by decide +kernel)

theorem lower59 : Slice (lower data) 59 60 :=
  high data 59 1 (by decide +kernel)

theorem h60 : Slice (row cfg data) 60 61 :=
  horizontal cfg data 60 1 (by decide +kernel)

theorem lower60 : Slice (lower data) 60 61 :=
  high data 60 1 (by decide +kernel)

theorem h61 : Slice (row cfg data) 61 62 :=
  horizontal cfg data 61 1 (by decide +kernel)

theorem lower61 : Slice (lower data) 61 62 :=
  high data 61 1 (by decide +kernel)

theorem h62 : Slice (row cfg data) 62 63 :=
  horizontal cfg data 62 1 (by decide +kernel)

theorem lower62 : Slice (lower data) 62 63 :=
  high data 62 1 (by decide +kernel)

theorem h63 : Slice (row cfg data) 63 64 :=
  horizontal cfg data 63 1 (by decide +kernel)

theorem lower63 : Slice (lower data) 63 64 :=
  high data 63 1 (by decide +kernel)

theorem h64 : Slice (row cfg data) 64 65 :=
  horizontal cfg data 64 1 (by decide +kernel)

theorem lower64 : Slice (lower data) 64 65 :=
  high data 64 1 (by decide +kernel)

theorem h65 : Slice (row cfg data) 65 66 :=
  horizontal cfg data 65 1 (by decide +kernel)

theorem lower65 : Slice (lower data) 65 66 :=
  high data 65 1 (by decide +kernel)

theorem h66 : Slice (row cfg data) 66 67 :=
  horizontal cfg data 66 1 (by decide +kernel)

theorem lower66 : Slice (lower data) 66 67 :=
  high data 66 1 (by decide +kernel)

theorem h67 : Slice (row cfg data) 67 68 :=
  horizontal cfg data 67 1 (by decide +kernel)

theorem lower67 : Slice (lower data) 67 68 :=
  high data 67 1 (by decide +kernel)

theorem h68 : Slice (row cfg data) 68 69 :=
  horizontal cfg data 68 1 (by decide +kernel)

theorem lower68 : Slice (lower data) 68 69 :=
  high data 68 1 (by decide +kernel)

theorem h69 : Slice (row cfg data) 69 70 :=
  horizontal cfg data 69 1 (by decide +kernel)

theorem lower69 : Slice (lower data) 69 70 :=
  high data 69 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
