import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1996 : Slice (row cfg data) 1996 2003 :=
  horizontal cfg data 1996 7 (by decide +kernel)

theorem h2003 : Slice (row cfg data) 2003 2009 :=
  horizontal cfg data 2003 6 (by decide +kernel)

theorem h2009 : Slice (row cfg data) 2009 2015 :=
  horizontal cfg data 2009 6 (by decide +kernel)

theorem h2015 : Slice (row cfg data) 2015 2021 :=
  horizontal cfg data 2015 6 (by decide +kernel)

theorem h2021 : Slice (row cfg data) 2021 2026 :=
  horizontal cfg data 2021 5 (by decide +kernel)

theorem h2026 : Slice (row cfg data) 2026 2031 :=
  horizontal cfg data 2026 5 (by decide +kernel)

theorem h2031 : Slice (row cfg data) 2031 2036 :=
  horizontal cfg data 2031 5 (by decide +kernel)

theorem h2036 : Slice (row cfg data) 2036 2041 :=
  horizontal cfg data 2036 5 (by decide +kernel)

theorem h2041 : Slice (row cfg data) 2041 2046 :=
  horizontal cfg data 2041 5 (by decide +kernel)

end E612.Odd.Weave.T9
