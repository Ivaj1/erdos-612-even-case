import Odd.WeaveFlex
namespace E612.Odd.Weave.Rated.U8
set_option maxHeartbeats 3000000000
set_option maxRecDepth 10000
set_option Elab.async false
noncomputable def data : Data := weaveData% ".lake/weave/extra8.raw"
def cfg : Rates :=
  ⟨⟨8, 100000000, 25878393710⟩,
   fun w => ([0, 1654, 2521, 1941, 1425, 1071, 585, 261, 0, 221, 424, 358, 784, 958, 933, 1199, 1305, 1394, 1468, 1525, 1566, 1590, 1598, 1590, 1566, 1525, 1468, 1394, 1305, 1199, 1077, 938, 783, 612, 424, 221] : List Nat)[w]?.getD 0,
   fun w => ([0, 8, 11041, 9123, 7206, 7251, 3381, 1491, 0, 27291, 26751, 21191, 25791, 25527, 23361, 24308, 23818, 23324, 22839, 22349, 21861, 21369, 20879, 20391, 19903, 19413, 18924, 18433, 17946, 17456, 16968, 16477, 15988, 15499, 15009, 14522] : List Nat)[w]?.getD 0,
   40⟩
end E612.Odd.Weave.Rated.U8
