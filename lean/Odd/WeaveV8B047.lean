import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1759 : Slice (row cfg data) 1759 1769 :=
  horizontal cfg data 1759 10 (by decide +kernel)

theorem h1769 : Slice (row cfg data) 1769 1779 :=
  horizontal cfg data 1769 10 (by decide +kernel)

theorem h1779 : Slice (row cfg data) 1779 1788 :=
  horizontal cfg data 1779 9 (by decide +kernel)

theorem h1788 : Slice (row cfg data) 1788 1797 :=
  horizontal cfg data 1788 9 (by decide +kernel)

theorem h1797 : Slice (row cfg data) 1797 1807 :=
  horizontal cfg data 1797 10 (by decide +kernel)

theorem h1807 : Slice (row cfg data) 1807 1817 :=
  horizontal cfg data 1807 10 (by decide +kernel)

theorem h1817 : Slice (row cfg data) 1817 1827 :=
  horizontal cfg data 1817 10 (by decide +kernel)

theorem h1827 : Slice (row cfg data) 1827 1837 :=
  horizontal cfg data 1827 10 (by decide +kernel)

theorem h1837 : Slice (row cfg data) 1837 1847 :=
  horizontal cfg data 1837 10 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
