import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h0 : Slice (row cfg data) 0 1 :=
  horizontal cfg data 0 1 (by decide +kernel)

theorem lower0 : Slice (lower data) 0 1 :=
  high data 0 1 (by decide +kernel)

theorem h1 : Slice (row cfg data) 1 2 :=
  horizontal cfg data 1 1 (by decide +kernel)

theorem lower1 : Slice (lower data) 1 2 :=
  high data 1 1 (by decide +kernel)

theorem h2 : Slice (row cfg data) 2 3 :=
  horizontal cfg data 2 1 (by decide +kernel)

theorem lower2 : Slice (lower data) 2 3 :=
  high data 2 1 (by decide +kernel)

theorem h3 : Slice (row cfg data) 3 4 :=
  horizontal cfg data 3 1 (by decide +kernel)

theorem lower3 : Slice (lower data) 3 4 :=
  high data 3 1 (by decide +kernel)

theorem h4 : Slice (row cfg data) 4 5 :=
  horizontal cfg data 4 1 (by decide +kernel)

theorem lower4 : Slice (lower data) 4 5 :=
  high data 4 1 (by decide +kernel)

theorem h5 : Slice (row cfg data) 5 6 :=
  horizontal cfg data 5 1 (by decide +kernel)

theorem lower5 : Slice (lower data) 5 6 :=
  high data 5 1 (by decide +kernel)

theorem h6 : Slice (row cfg data) 6 7 :=
  horizontal cfg data 6 1 (by decide +kernel)

theorem lower6 : Slice (lower data) 6 7 :=
  high data 6 1 (by decide +kernel)

theorem h7 : Slice (row cfg data) 7 8 :=
  horizontal cfg data 7 1 (by decide +kernel)

theorem lower7 : Slice (lower data) 7 8 :=
  high data 7 1 (by decide +kernel)

theorem h8 : Slice (row cfg data) 8 9 :=
  horizontal cfg data 8 1 (by decide +kernel)

theorem lower8 : Slice (lower data) 8 9 :=
  high data 8 1 (by decide +kernel)

theorem h9 : Slice (row cfg data) 9 10 :=
  horizontal cfg data 9 1 (by decide +kernel)

theorem lower9 : Slice (lower data) 9 10 :=
  high data 9 1 (by decide +kernel)

theorem h10 : Slice (row cfg data) 10 11 :=
  horizontal cfg data 10 1 (by decide +kernel)

theorem lower10 : Slice (lower data) 10 11 :=
  high data 10 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
