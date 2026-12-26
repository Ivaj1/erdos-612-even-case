import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h956 : Slice (row cfg data) 956 961 :=
  horizontal cfg data 956 5 (by decide +kernel)

theorem lower956 : Slice (lower data) 956 961 :=
  high data 956 5 (by decide +kernel)

theorem h961 : Slice (row cfg data) 961 966 :=
  horizontal cfg data 961 5 (by decide +kernel)

theorem lower961 : Slice (lower data) 961 966 :=
  high data 961 5 (by decide +kernel)

theorem h966 : Slice (row cfg data) 966 971 :=
  horizontal cfg data 966 5 (by decide +kernel)

theorem lower966 : Slice (lower data) 966 971 :=
  high data 966 5 (by decide +kernel)

theorem h971 : Slice (row cfg data) 971 976 :=
  horizontal cfg data 971 5 (by decide +kernel)

theorem lower971 : Slice (lower data) 971 976 :=
  high data 971 5 (by decide +kernel)

theorem h976 : Slice (row cfg data) 976 981 :=
  horizontal cfg data 976 5 (by decide +kernel)

theorem lower976 : Slice (lower data) 976 981 :=
  high data 976 5 (by decide +kernel)

theorem h981 : Slice (row cfg data) 981 986 :=
  horizontal cfg data 981 5 (by decide +kernel)

theorem lower981 : Slice (lower data) 981 986 :=
  high data 981 5 (by decide +kernel)

theorem h986 : Slice (row cfg data) 986 991 :=
  horizontal cfg data 986 5 (by decide +kernel)

theorem lower986 : Slice (lower data) 986 991 :=
  high data 986 5 (by decide +kernel)

theorem h991 : Slice (row cfg data) 991 996 :=
  horizontal cfg data 991 5 (by decide +kernel)

theorem lower991 : Slice (lower data) 991 996 :=
  high data 991 5 (by decide +kernel)

theorem h996 : Slice (row cfg data) 996 1001 :=
  horizontal cfg data 996 5 (by decide +kernel)

theorem lower996 : Slice (lower data) 996 1001 :=
  high data 996 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
