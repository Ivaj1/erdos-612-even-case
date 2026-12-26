import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h246 : Slice (row cfg data) 246 249 :=
  horizontal cfg data 246 3 (by decide +kernel)

theorem lower246 : Slice (lower data) 246 249 :=
  high data 246 3 (by decide +kernel)

theorem h249 : Slice (row cfg data) 249 252 :=
  horizontal cfg data 249 3 (by decide +kernel)

theorem lower249 : Slice (lower data) 249 252 :=
  high data 249 3 (by decide +kernel)

theorem h252 : Slice (row cfg data) 252 255 :=
  horizontal cfg data 252 3 (by decide +kernel)

theorem lower252 : Slice (lower data) 252 255 :=
  high data 252 3 (by decide +kernel)

theorem h255 : Slice (row cfg data) 255 258 :=
  horizontal cfg data 255 3 (by decide +kernel)

theorem lower255 : Slice (lower data) 255 258 :=
  high data 255 3 (by decide +kernel)

theorem h258 : Slice (row cfg data) 258 261 :=
  horizontal cfg data 258 3 (by decide +kernel)

theorem lower258 : Slice (lower data) 258 261 :=
  high data 258 3 (by decide +kernel)

theorem h261 : Slice (row cfg data) 261 264 :=
  horizontal cfg data 261 3 (by decide +kernel)

theorem lower261 : Slice (lower data) 261 264 :=
  high data 261 3 (by decide +kernel)

theorem h264 : Slice (row cfg data) 264 267 :=
  horizontal cfg data 264 3 (by decide +kernel)

theorem lower264 : Slice (lower data) 264 267 :=
  high data 264 3 (by decide +kernel)

theorem h267 : Slice (row cfg data) 267 270 :=
  horizontal cfg data 267 3 (by decide +kernel)

theorem lower267 : Slice (lower data) 267 270 :=
  high data 267 3 (by decide +kernel)

theorem h270 : Slice (row cfg data) 270 273 :=
  horizontal cfg data 270 3 (by decide +kernel)

theorem lower270 : Slice (lower data) 270 273 :=
  high data 270 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
