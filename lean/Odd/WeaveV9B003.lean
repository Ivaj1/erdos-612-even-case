import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h31 : Slice (row cfg data) 31 32 :=
  horizontal cfg data 31 1 (by decide +kernel)

theorem lower31 : Slice (lower data) 31 32 :=
  high data 31 1 (by decide +kernel)

theorem h32 : Slice (row cfg data) 32 33 :=
  horizontal cfg data 32 1 (by decide +kernel)

theorem lower32 : Slice (lower data) 32 33 :=
  high data 32 1 (by decide +kernel)

theorem h33 : Slice (row cfg data) 33 34 :=
  horizontal cfg data 33 1 (by decide +kernel)

theorem lower33 : Slice (lower data) 33 34 :=
  high data 33 1 (by decide +kernel)

theorem h34 : Slice (row cfg data) 34 35 :=
  horizontal cfg data 34 1 (by decide +kernel)

theorem lower34 : Slice (lower data) 34 35 :=
  high data 34 1 (by decide +kernel)

theorem h35 : Slice (row cfg data) 35 36 :=
  horizontal cfg data 35 1 (by decide +kernel)

theorem lower35 : Slice (lower data) 35 36 :=
  high data 35 1 (by decide +kernel)

theorem h36 : Slice (row cfg data) 36 37 :=
  horizontal cfg data 36 1 (by decide +kernel)

theorem lower36 : Slice (lower data) 36 37 :=
  high data 36 1 (by decide +kernel)

theorem h37 : Slice (row cfg data) 37 38 :=
  horizontal cfg data 37 1 (by decide +kernel)

theorem lower37 : Slice (lower data) 37 38 :=
  high data 37 1 (by decide +kernel)

theorem h38 : Slice (row cfg data) 38 39 :=
  horizontal cfg data 38 1 (by decide +kernel)

theorem lower38 : Slice (lower data) 38 39 :=
  high data 38 1 (by decide +kernel)

theorem h39 : Slice (row cfg data) 39 40 :=
  horizontal cfg data 39 1 (by decide +kernel)

theorem lower39 : Slice (lower data) 39 40 :=
  high data 39 1 (by decide +kernel)

theorem h40 : Slice (row cfg data) 40 41 :=
  horizontal cfg data 40 1 (by decide +kernel)

theorem lower40 : Slice (lower data) 40 41 :=
  high data 40 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
