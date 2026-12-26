import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h736 : Slice (row cfg data) 736 740 :=
  horizontal cfg data 736 4 (by decide +kernel)

theorem lower736 : Slice (lower data) 736 740 :=
  high data 736 4 (by decide +kernel)

theorem h740 : Slice (row cfg data) 740 744 :=
  horizontal cfg data 740 4 (by decide +kernel)

theorem lower740 : Slice (lower data) 740 744 :=
  high data 740 4 (by decide +kernel)

theorem h744 : Slice (row cfg data) 744 748 :=
  horizontal cfg data 744 4 (by decide +kernel)

theorem lower744 : Slice (lower data) 744 748 :=
  high data 744 4 (by decide +kernel)

theorem h748 : Slice (row cfg data) 748 752 :=
  horizontal cfg data 748 4 (by decide +kernel)

theorem lower748 : Slice (lower data) 748 752 :=
  high data 748 4 (by decide +kernel)

theorem h752 : Slice (row cfg data) 752 756 :=
  horizontal cfg data 752 4 (by decide +kernel)

theorem lower752 : Slice (lower data) 752 756 :=
  high data 752 4 (by decide +kernel)

theorem h756 : Slice (row cfg data) 756 760 :=
  horizontal cfg data 756 4 (by decide +kernel)

theorem lower756 : Slice (lower data) 756 760 :=
  high data 756 4 (by decide +kernel)

theorem h760 : Slice (row cfg data) 760 764 :=
  horizontal cfg data 760 4 (by decide +kernel)

theorem lower760 : Slice (lower data) 760 764 :=
  high data 760 4 (by decide +kernel)

theorem h764 : Slice (row cfg data) 764 768 :=
  horizontal cfg data 764 4 (by decide +kernel)

theorem lower764 : Slice (lower data) 764 768 :=
  high data 764 4 (by decide +kernel)

theorem h768 : Slice (row cfg data) 768 772 :=
  horizontal cfg data 768 4 (by decide +kernel)

theorem lower768 : Slice (lower data) 768 772 :=
  high data 768 4 (by decide +kernel)

theorem h772 : Slice (row cfg data) 772 776 :=
  horizontal cfg data 772 4 (by decide +kernel)

theorem lower772 : Slice (lower data) 772 776 :=
  high data 772 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
