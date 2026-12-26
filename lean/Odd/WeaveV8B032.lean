import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h792 : Slice (row cfg data) 792 797 :=
  horizontal cfg data 792 5 (by decide +kernel)

theorem h797 : Slice (row cfg data) 797 802 :=
  horizontal cfg data 797 5 (by decide +kernel)

theorem h802 : Slice (row cfg data) 802 807 :=
  horizontal cfg data 802 5 (by decide +kernel)

theorem h807 : Slice (row cfg data) 807 812 :=
  horizontal cfg data 807 5 (by decide +kernel)

theorem h812 : Slice (row cfg data) 812 817 :=
  horizontal cfg data 812 5 (by decide +kernel)

theorem h817 : Slice (row cfg data) 817 822 :=
  horizontal cfg data 817 5 (by decide +kernel)

theorem h822 : Slice (row cfg data) 822 827 :=
  horizontal cfg data 822 5 (by decide +kernel)

theorem h827 : Slice (row cfg data) 827 832 :=
  horizontal cfg data 827 5 (by decide +kernel)

theorem h832 : Slice (row cfg data) 832 837 :=
  horizontal cfg data 832 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
