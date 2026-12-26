import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h911 : Slice (row cfg data) 911 916 :=
  horizontal cfg data 911 5 (by decide +kernel)

theorem h916 : Slice (row cfg data) 916 921 :=
  horizontal cfg data 916 5 (by decide +kernel)

theorem h921 : Slice (row cfg data) 921 926 :=
  horizontal cfg data 921 5 (by decide +kernel)

theorem h926 : Slice (row cfg data) 926 931 :=
  horizontal cfg data 926 5 (by decide +kernel)

theorem h931 : Slice (row cfg data) 931 936 :=
  horizontal cfg data 931 5 (by decide +kernel)

theorem h936 : Slice (row cfg data) 936 941 :=
  horizontal cfg data 936 5 (by decide +kernel)

theorem h941 : Slice (row cfg data) 941 946 :=
  horizontal cfg data 941 5 (by decide +kernel)

theorem h946 : Slice (row cfg data) 946 951 :=
  horizontal cfg data 946 5 (by decide +kernel)

theorem h951 : Slice (row cfg data) 951 956 :=
  horizontal cfg data 951 5 (by decide +kernel)

end E612.Odd.Weave.T9
