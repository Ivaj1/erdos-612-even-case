import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h11 : Slice (row cfg data) 11 12 :=
  horizontal cfg data 11 1 (by decide +kernel)

theorem lower11 : Slice (lower data) 11 12 :=
  high data 11 1 (by decide +kernel)

theorem h12 : Slice (row cfg data) 12 13 :=
  horizontal cfg data 12 1 (by decide +kernel)

theorem lower12 : Slice (lower data) 12 13 :=
  high data 12 1 (by decide +kernel)

theorem h13 : Slice (row cfg data) 13 14 :=
  horizontal cfg data 13 1 (by decide +kernel)

theorem lower13 : Slice (lower data) 13 14 :=
  high data 13 1 (by decide +kernel)

theorem h14 : Slice (row cfg data) 14 15 :=
  horizontal cfg data 14 1 (by decide +kernel)

theorem lower14 : Slice (lower data) 14 15 :=
  high data 14 1 (by decide +kernel)

theorem h15 : Slice (row cfg data) 15 16 :=
  horizontal cfg data 15 1 (by decide +kernel)

theorem lower15 : Slice (lower data) 15 16 :=
  high data 15 1 (by decide +kernel)

theorem h16 : Slice (row cfg data) 16 17 :=
  horizontal cfg data 16 1 (by decide +kernel)

theorem lower16 : Slice (lower data) 16 17 :=
  high data 16 1 (by decide +kernel)

theorem h17 : Slice (row cfg data) 17 18 :=
  horizontal cfg data 17 1 (by decide +kernel)

theorem lower17 : Slice (lower data) 17 18 :=
  high data 17 1 (by decide +kernel)

theorem h18 : Slice (row cfg data) 18 19 :=
  horizontal cfg data 18 1 (by decide +kernel)

theorem lower18 : Slice (lower data) 18 19 :=
  high data 18 1 (by decide +kernel)

theorem h19 : Slice (row cfg data) 19 20 :=
  horizontal cfg data 19 1 (by decide +kernel)

theorem lower19 : Slice (lower data) 19 20 :=
  high data 19 1 (by decide +kernel)

theorem h20 : Slice (row cfg data) 20 21 :=
  horizontal cfg data 20 1 (by decide +kernel)

theorem lower20 : Slice (lower data) 20 21 :=
  high data 20 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
