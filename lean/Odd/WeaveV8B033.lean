import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h837 : Slice (row cfg data) 837 842 :=
  horizontal cfg data 837 5 (by decide +kernel)

theorem h842 : Slice (row cfg data) 842 847 :=
  horizontal cfg data 842 5 (by decide +kernel)

theorem h847 : Slice (row cfg data) 847 853 :=
  horizontal cfg data 847 6 (by decide +kernel)

theorem h853 : Slice (row cfg data) 853 859 :=
  horizontal cfg data 853 6 (by decide +kernel)

theorem h859 : Slice (row cfg data) 859 865 :=
  horizontal cfg data 859 6 (by decide +kernel)

theorem h865 : Slice (row cfg data) 865 871 :=
  horizontal cfg data 865 6 (by decide +kernel)

theorem h871 : Slice (row cfg data) 871 877 :=
  horizontal cfg data 871 6 (by decide +kernel)

theorem h877 : Slice (row cfg data) 877 883 :=
  horizontal cfg data 877 6 (by decide +kernel)

theorem h883 : Slice (row cfg data) 883 889 :=
  horizontal cfg data 883 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
