import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h41 : Slice (row cfg data) 41 42 :=
  horizontal cfg data 41 1 (by decide +kernel)

theorem lower41 : Slice (lower data) 41 42 :=
  high data 41 1 (by decide +kernel)

theorem h42 : Slice (row cfg data) 42 43 :=
  horizontal cfg data 42 1 (by decide +kernel)

theorem lower42 : Slice (lower data) 42 43 :=
  high data 42 1 (by decide +kernel)

theorem h43 : Slice (row cfg data) 43 44 :=
  horizontal cfg data 43 1 (by decide +kernel)

theorem lower43 : Slice (lower data) 43 44 :=
  high data 43 1 (by decide +kernel)

theorem h44 : Slice (row cfg data) 44 45 :=
  horizontal cfg data 44 1 (by decide +kernel)

theorem lower44 : Slice (lower data) 44 45 :=
  high data 44 1 (by decide +kernel)

theorem h45 : Slice (row cfg data) 45 46 :=
  horizontal cfg data 45 1 (by decide +kernel)

theorem lower45 : Slice (lower data) 45 46 :=
  high data 45 1 (by decide +kernel)

theorem h46 : Slice (row cfg data) 46 47 :=
  horizontal cfg data 46 1 (by decide +kernel)

theorem lower46 : Slice (lower data) 46 47 :=
  high data 46 1 (by decide +kernel)

theorem h47 : Slice (row cfg data) 47 48 :=
  horizontal cfg data 47 1 (by decide +kernel)

theorem lower47 : Slice (lower data) 47 48 :=
  high data 47 1 (by decide +kernel)

theorem h48 : Slice (row cfg data) 48 49 :=
  horizontal cfg data 48 1 (by decide +kernel)

theorem lower48 : Slice (lower data) 48 49 :=
  high data 48 1 (by decide +kernel)

theorem h49 : Slice (row cfg data) 49 50 :=
  horizontal cfg data 49 1 (by decide +kernel)

theorem lower49 : Slice (lower data) 49 50 :=
  high data 49 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
