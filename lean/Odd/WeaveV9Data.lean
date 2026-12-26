import Odd.WeaveFlex
namespace E612.Odd.Weave.Rated.U9
set_option maxHeartbeats 3000000000
set_option maxRecDepth 10000
set_option Elab.async false
noncomputable def data : Data := weaveData% ".lake/weave/warp9.raw"
def cfg : Rates :=
  ⟨⟨9, 100000000, 37783962540⟩,
   fun w => ([0, 288, 345, 275, 256, 191, 105, 51, 28, 0, 24, 46, 66, 210, 137, 116, 54, 28, 147, 154, 159, 163, 165, 165, 163, 159, 154, 147, 138, 127, 114, 100, 84, 66, 46, 24] : List Nat)[w]?.getD 0,
   fun w => ([0, 5391, 10572, 9226, 11319, 9973, 5001, 1296, 2271, 0, 17871, 17481, 17091, 28986, 19197, 16051, 11519, 9876, 14881, 14517, 14148, 13808, 13461, 13107, 12749, 12386, 12043, 11696, 11343, 10987, 10628, 10283, 9935, 9583, 9228, 8871] : List Nat)[w]?.getD 0,
   260⟩
end E612.Odd.Weave.Rated.U9
