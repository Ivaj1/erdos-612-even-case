import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1770 : Slice (row cfg data) 1770 1777 :=
  horizontal cfg data 1770 7 (by decide +kernel)

theorem lower1770 : Slice (lower data) 1770 1777 :=
  high data 1770 7 (by decide +kernel)

theorem h1777 : Slice (row cfg data) 1777 1784 :=
  horizontal cfg data 1777 7 (by decide +kernel)

theorem lower1777 : Slice (lower data) 1777 1784 :=
  high data 1777 7 (by decide +kernel)

theorem h1784 : Slice (row cfg data) 1784 1790 :=
  horizontal cfg data 1784 6 (by decide +kernel)

theorem lower1784 : Slice (lower data) 1784 1790 :=
  high data 1784 6 (by decide +kernel)

theorem h1790 : Slice (row cfg data) 1790 1796 :=
  horizontal cfg data 1790 6 (by decide +kernel)

theorem lower1790 : Slice (lower data) 1790 1796 :=
  high data 1790 6 (by decide +kernel)

theorem h1796 : Slice (row cfg data) 1796 1802 :=
  horizontal cfg data 1796 6 (by decide +kernel)

theorem lower1796 : Slice (lower data) 1796 1802 :=
  high data 1796 6 (by decide +kernel)

theorem h1802 : Slice (row cfg data) 1802 1809 :=
  horizontal cfg data 1802 7 (by decide +kernel)

theorem lower1802 : Slice (lower data) 1802 1809 :=
  high data 1802 7 (by decide +kernel)

theorem h1809 : Slice (row cfg data) 1809 1816 :=
  horizontal cfg data 1809 7 (by decide +kernel)

theorem lower1809 : Slice (lower data) 1809 1816 :=
  high data 1809 7 (by decide +kernel)

theorem h1816 : Slice (row cfg data) 1816 1822 :=
  horizontal cfg data 1816 6 (by decide +kernel)

theorem lower1816 : Slice (lower data) 1816 1822 :=
  high data 1816 6 (by decide +kernel)

theorem h1822 : Slice (row cfg data) 1822 1828 :=
  horizontal cfg data 1822 6 (by decide +kernel)

theorem lower1822 : Slice (lower data) 1822 1828 :=
  high data 1822 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
