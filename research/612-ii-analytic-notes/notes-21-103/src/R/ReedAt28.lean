import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word28 : List Int := [
  2, 163, 104, 1, 120, 147, 2, 76, 184, 10, 35, 197,
  41, 7, 180, 82, 3, 141, 125, 2, 98, 168, 3, 55,
  195, 22, 20, 192, 60]

theorem at28 : Counter 3 28 := by
  apply direct (s:=word28)
  decide +kernel
end E612.Reed
