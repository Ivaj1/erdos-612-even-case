import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word31short : List Int := [44, 220, 38, 12, 204, 83, 3, 164, 130, 3, 116, 179, 2, 68, 212, 21, 26, 214, 62, 3, 185, 109, 3, 137, 157, 3, 90, 200, 8]

theorem at31short : Counter 3 31 := by
  apply direct (s:=word31short)
  decide +kernel
end E612.Reed
