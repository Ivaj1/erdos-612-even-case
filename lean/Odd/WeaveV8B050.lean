import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2002 : Slice (row cfg data) 2002 2008 :=
  horizontal cfg data 2002 6 (by decide +kernel)

theorem h2008 : Slice (row cfg data) 2008 2014 :=
  horizontal cfg data 2008 6 (by decide +kernel)

theorem h2014 : Slice (row cfg data) 2014 2020 :=
  horizontal cfg data 2014 6 (by decide +kernel)

theorem h2020 : Slice (row cfg data) 2020 2026 :=
  horizontal cfg data 2020 6 (by decide +kernel)

theorem h2026 : Slice (row cfg data) 2026 2032 :=
  horizontal cfg data 2026 6 (by decide +kernel)

theorem h2032 : Slice (row cfg data) 2032 2038 :=
  horizontal cfg data 2032 6 (by decide +kernel)

theorem h2038 : Slice (row cfg data) 2038 2043 :=
  horizontal cfg data 2038 5 (by decide +kernel)

theorem h2043 : Slice (row cfg data) 2043 2048 :=
  horizontal cfg data 2043 5 (by decide +kernel)

theorem h2048 : Slice (row cfg data) 2048 2053 :=
  horizontal cfg data 2048 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
