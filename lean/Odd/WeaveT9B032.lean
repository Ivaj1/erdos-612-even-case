import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h736 : Slice (row cfg data) 736 740 :=
  horizontal cfg data 736 4 (by decide +kernel)

theorem h740 : Slice (row cfg data) 740 744 :=
  horizontal cfg data 740 4 (by decide +kernel)

theorem h744 : Slice (row cfg data) 744 748 :=
  horizontal cfg data 744 4 (by decide +kernel)

theorem h748 : Slice (row cfg data) 748 752 :=
  horizontal cfg data 748 4 (by decide +kernel)

theorem h752 : Slice (row cfg data) 752 756 :=
  horizontal cfg data 752 4 (by decide +kernel)

theorem h756 : Slice (row cfg data) 756 760 :=
  horizontal cfg data 756 4 (by decide +kernel)

theorem h760 : Slice (row cfg data) 760 764 :=
  horizontal cfg data 760 4 (by decide +kernel)

theorem h764 : Slice (row cfg data) 764 768 :=
  horizontal cfg data 764 4 (by decide +kernel)

theorem h768 : Slice (row cfg data) 768 772 :=
  horizontal cfg data 768 4 (by decide +kernel)

theorem h772 : Slice (row cfg data) 772 776 :=
  horizontal cfg data 772 4 (by decide +kernel)

end E612.Odd.Weave.T9
