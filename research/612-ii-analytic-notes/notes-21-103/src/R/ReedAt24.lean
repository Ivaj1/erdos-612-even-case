import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word24 : List Int := [
  32, 176, 28, 2, 164, 64, 2, 127, 101, 2, 90, 138,
  2, 53, 164, 16, 20, 166, 48, 2, 143, 85, 2, 106,
  122, 2, 69, 160, 1]

theorem at24 : Counter 3 24 := by
  apply direct (s:=word24)
  decide +kernel
end E612.Reed
