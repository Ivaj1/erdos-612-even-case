import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1847 : Slice (row cfg data) 1847 1857 :=
  horizontal cfg data 1847 10 (by decide +kernel)

theorem h1857 : Slice (row cfg data) 1857 1867 :=
  horizontal cfg data 1857 10 (by decide +kernel)

theorem h1867 : Slice (row cfg data) 1867 1876 :=
  horizontal cfg data 1867 9 (by decide +kernel)

theorem h1876 : Slice (row cfg data) 1876 1885 :=
  horizontal cfg data 1876 9 (by decide +kernel)

theorem h1885 : Slice (row cfg data) 1885 1894 :=
  horizontal cfg data 1885 9 (by decide +kernel)

theorem h1894 : Slice (row cfg data) 1894 1903 :=
  horizontal cfg data 1894 9 (by decide +kernel)

theorem h1903 : Slice (row cfg data) 1903 1912 :=
  horizontal cfg data 1903 9 (by decide +kernel)

theorem h1912 : Slice (row cfg data) 1912 1921 :=
  horizontal cfg data 1912 9 (by decide +kernel)

theorem h1921 : Slice (row cfg data) 1921 1930 :=
  horizontal cfg data 1921 9 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
