import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h866 : Slice (row cfg data) 866 871 :=
  horizontal cfg data 866 5 (by decide +kernel)

theorem h871 : Slice (row cfg data) 871 876 :=
  horizontal cfg data 871 5 (by decide +kernel)

theorem h876 : Slice (row cfg data) 876 881 :=
  horizontal cfg data 876 5 (by decide +kernel)

theorem h881 : Slice (row cfg data) 881 886 :=
  horizontal cfg data 881 5 (by decide +kernel)

theorem h886 : Slice (row cfg data) 886 891 :=
  horizontal cfg data 886 5 (by decide +kernel)

theorem h891 : Slice (row cfg data) 891 896 :=
  horizontal cfg data 891 5 (by decide +kernel)

theorem h896 : Slice (row cfg data) 896 901 :=
  horizontal cfg data 896 5 (by decide +kernel)

theorem h901 : Slice (row cfg data) 901 906 :=
  horizontal cfg data 901 5 (by decide +kernel)

theorem h906 : Slice (row cfg data) 906 911 :=
  horizontal cfg data 906 5 (by decide +kernel)

end E612.Odd.Weave.T9
