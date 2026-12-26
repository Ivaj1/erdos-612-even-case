import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h821 : Slice (row cfg data) 821 826 :=
  horizontal cfg data 821 5 (by decide +kernel)

theorem h826 : Slice (row cfg data) 826 831 :=
  horizontal cfg data 826 5 (by decide +kernel)

theorem h831 : Slice (row cfg data) 831 836 :=
  horizontal cfg data 831 5 (by decide +kernel)

theorem h836 : Slice (row cfg data) 836 841 :=
  horizontal cfg data 836 5 (by decide +kernel)

theorem h841 : Slice (row cfg data) 841 846 :=
  horizontal cfg data 841 5 (by decide +kernel)

theorem h846 : Slice (row cfg data) 846 851 :=
  horizontal cfg data 846 5 (by decide +kernel)

theorem h851 : Slice (row cfg data) 851 856 :=
  horizontal cfg data 851 5 (by decide +kernel)

theorem h856 : Slice (row cfg data) 856 861 :=
  horizontal cfg data 856 5 (by decide +kernel)

theorem h861 : Slice (row cfg data) 861 866 :=
  horizontal cfg data 861 5 (by decide +kernel)

end E612.Odd.Weave.T9
