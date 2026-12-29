import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word31 : List Int := [
  2, 212, 84, 1, 164, 132, 2, 115, 181, 1, 67, 214,
  21, 24, 216, 62, 1, 186, 110, 2, 137, 159, 1, 89,
  208, 1, 40, 227, 38, 2, 210, 86, 1, 162, 134, 2,
  113, 183, 1, 65, 215, 22, 22, 215, 65, 1, 183, 113,
  2, 134, 162, 1, 86, 210, 2, 38, 227, 40, 1, 208,
  89, 1, 159, 137, 2, 110, 186, 1, 62, 216, 24, 21,
  214, 67, 1, 181, 115, 2, 132, 164, 1, 84, 212, 2,
  36, 232, 36]

theorem at31 : Counter 3 31 := by
  apply direct (s:=word31)
  decide +kernel
end E612.Reed
