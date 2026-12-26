import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h696 : Slice (row cfg data) 696 700 :=
  horizontal cfg data 696 4 (by decide +kernel)

theorem lower696 : Slice (lower data) 696 700 :=
  high data 696 4 (by decide +kernel)

theorem h700 : Slice (row cfg data) 700 704 :=
  horizontal cfg data 700 4 (by decide +kernel)

theorem lower700 : Slice (lower data) 700 704 :=
  high data 700 4 (by decide +kernel)

theorem h704 : Slice (row cfg data) 704 708 :=
  horizontal cfg data 704 4 (by decide +kernel)

theorem lower704 : Slice (lower data) 704 708 :=
  high data 704 4 (by decide +kernel)

theorem h708 : Slice (row cfg data) 708 712 :=
  horizontal cfg data 708 4 (by decide +kernel)

theorem lower708 : Slice (lower data) 708 712 :=
  high data 708 4 (by decide +kernel)

theorem h712 : Slice (row cfg data) 712 716 :=
  horizontal cfg data 712 4 (by decide +kernel)

theorem lower712 : Slice (lower data) 712 716 :=
  high data 712 4 (by decide +kernel)

theorem h716 : Slice (row cfg data) 716 720 :=
  horizontal cfg data 716 4 (by decide +kernel)

theorem lower716 : Slice (lower data) 716 720 :=
  high data 716 4 (by decide +kernel)

theorem h720 : Slice (row cfg data) 720 724 :=
  horizontal cfg data 720 4 (by decide +kernel)

theorem lower720 : Slice (lower data) 720 724 :=
  high data 720 4 (by decide +kernel)

theorem h724 : Slice (row cfg data) 724 728 :=
  horizontal cfg data 724 4 (by decide +kernel)

theorem lower724 : Slice (lower data) 724 728 :=
  high data 724 4 (by decide +kernel)

theorem h728 : Slice (row cfg data) 728 732 :=
  horizontal cfg data 728 4 (by decide +kernel)

theorem lower728 : Slice (lower data) 728 732 :=
  high data 728 4 (by decide +kernel)

theorem h732 : Slice (row cfg data) 732 736 :=
  horizontal cfg data 732 4 (by decide +kernel)

theorem lower732 : Slice (lower data) 732 736 :=
  high data 732 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
