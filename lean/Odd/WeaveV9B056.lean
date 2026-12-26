import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1996 : Slice (row cfg data) 1996 2003 :=
  horizontal cfg data 1996 7 (by decide +kernel)

theorem lower1996 : Slice (lower data) 1996 2003 :=
  high data 1996 7 (by decide +kernel)

theorem h2003 : Slice (row cfg data) 2003 2009 :=
  horizontal cfg data 2003 6 (by decide +kernel)

theorem lower2003 : Slice (lower data) 2003 2009 :=
  high data 2003 6 (by decide +kernel)

theorem h2009 : Slice (row cfg data) 2009 2015 :=
  horizontal cfg data 2009 6 (by decide +kernel)

theorem lower2009 : Slice (lower data) 2009 2015 :=
  high data 2009 6 (by decide +kernel)

theorem h2015 : Slice (row cfg data) 2015 2021 :=
  horizontal cfg data 2015 6 (by decide +kernel)

theorem lower2015 : Slice (lower data) 2015 2021 :=
  high data 2015 6 (by decide +kernel)

theorem h2021 : Slice (row cfg data) 2021 2026 :=
  horizontal cfg data 2021 5 (by decide +kernel)

theorem lower2021 : Slice (lower data) 2021 2026 :=
  high data 2021 5 (by decide +kernel)

theorem h2026 : Slice (row cfg data) 2026 2031 :=
  horizontal cfg data 2026 5 (by decide +kernel)

theorem lower2026 : Slice (lower data) 2026 2031 :=
  high data 2026 5 (by decide +kernel)

theorem h2031 : Slice (row cfg data) 2031 2036 :=
  horizontal cfg data 2031 5 (by decide +kernel)

theorem lower2031 : Slice (lower data) 2031 2036 :=
  high data 2031 5 (by decide +kernel)

theorem h2036 : Slice (row cfg data) 2036 2041 :=
  horizontal cfg data 2036 5 (by decide +kernel)

theorem lower2036 : Slice (lower data) 2036 2041 :=
  high data 2036 5 (by decide +kernel)

theorem h2041 : Slice (row cfg data) 2041 2046 :=
  horizontal cfg data 2041 5 (by decide +kernel)

theorem lower2041 : Slice (lower data) 2041 2046 :=
  high data 2041 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
