import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2438 : Slice (row cfg data) 2438 2483 :=
  horizontal cfg data 2438 45 (by decide +kernel)

theorem lower2438 : Slice (lower data) 2438 2483 :=
  high data 2438 45 (by decide +kernel)

theorem h2483 : Slice (row cfg data) 2483 2535 :=
  horizontal cfg data 2483 52 (by decide +kernel)

theorem lower2483 : Slice (lower data) 2483 2535 :=
  high data 2483 52 (by decide +kernel)

theorem h2535 : Slice (row cfg data) 2535 2598 :=
  horizontal cfg data 2535 63 (by decide +kernel)

theorem lower2535 : Slice (lower data) 2535 2598 :=
  high data 2535 63 (by decide +kernel)

theorem h2598 : Slice (row cfg data) 2598 2683 :=
  horizontal cfg data 2598 85 (by decide +kernel)

theorem lower2598 : Slice (lower data) 2598 2683 :=
  high data 2598 85 (by decide +kernel)

theorem h2683 : Slice (row cfg data) 2683 2848 :=
  horizontal cfg data 2683 165 (by decide +kernel)

theorem lower2683 : Slice (lower data) 2683 2848 :=
  high data 2683 165 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
