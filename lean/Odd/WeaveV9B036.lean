import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h911 : Slice (row cfg data) 911 916 :=
  horizontal cfg data 911 5 (by decide +kernel)

theorem lower911 : Slice (lower data) 911 916 :=
  high data 911 5 (by decide +kernel)

theorem h916 : Slice (row cfg data) 916 921 :=
  horizontal cfg data 916 5 (by decide +kernel)

theorem lower916 : Slice (lower data) 916 921 :=
  high data 916 5 (by decide +kernel)

theorem h921 : Slice (row cfg data) 921 926 :=
  horizontal cfg data 921 5 (by decide +kernel)

theorem lower921 : Slice (lower data) 921 926 :=
  high data 921 5 (by decide +kernel)

theorem h926 : Slice (row cfg data) 926 931 :=
  horizontal cfg data 926 5 (by decide +kernel)

theorem lower926 : Slice (lower data) 926 931 :=
  high data 926 5 (by decide +kernel)

theorem h931 : Slice (row cfg data) 931 936 :=
  horizontal cfg data 931 5 (by decide +kernel)

theorem lower931 : Slice (lower data) 931 936 :=
  high data 931 5 (by decide +kernel)

theorem h936 : Slice (row cfg data) 936 941 :=
  horizontal cfg data 936 5 (by decide +kernel)

theorem lower936 : Slice (lower data) 936 941 :=
  high data 936 5 (by decide +kernel)

theorem h941 : Slice (row cfg data) 941 946 :=
  horizontal cfg data 941 5 (by decide +kernel)

theorem lower941 : Slice (lower data) 941 946 :=
  high data 941 5 (by decide +kernel)

theorem h946 : Slice (row cfg data) 946 951 :=
  horizontal cfg data 946 5 (by decide +kernel)

theorem lower946 : Slice (lower data) 946 951 :=
  high data 946 5 (by decide +kernel)

theorem h951 : Slice (row cfg data) 951 956 :=
  horizontal cfg data 951 5 (by decide +kernel)

theorem lower951 : Slice (lower data) 951 956 :=
  high data 951 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
