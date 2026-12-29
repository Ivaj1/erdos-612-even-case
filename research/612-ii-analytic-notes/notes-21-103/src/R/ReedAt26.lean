import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word26 : List Int := [
  112, 2, 95, 153, 1, 55, 180, 18, 19, 181, 53, 1,
  155, 93, 2, 114, 132, 4, 74, 167, 9, 37, 181, 35,
  10, 168, 72, 4, 134]

theorem at26 : Counter 3 26 := by
  apply direct (s:=word26)
  decide +kernel
end E612.Reed
