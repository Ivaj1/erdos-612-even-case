import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word23 : List Int := [
  1, 55, 156, 12, 22, 161, 42, 2, 141, 78, 1, 106,
  114, 1, 70, 148, 4, 34, 163, 28, 8, 152, 62, 1,
  122, 98, 1, 86, 134, 1, 50, 158, 16, 18, 159, 47,
  2, 136, 83, 1, 101, 117, 4, 65, 148, 8, 32, 160,
  32, 8, 148, 65, 4, 117, 101, 1, 83, 136, 2, 47,
  159, 18, 16, 158, 50, 1, 134, 86, 1, 98, 122, 1,
  62, 152, 8, 28, 163, 34, 4, 148, 69, 2, 114, 105,
  1, 79, 139, 4, 43, 159, 22, 14, 155, 54, 2, 129,
  90, 1, 94, 126, 1, 58, 154, 12, 24, 160, 40, 4,
  142, 74, 4, 108, 108, 4, 74, 142, 4, 40, 160, 24,
  12, 154, 57, 2, 126, 93, 1, 91, 129]

theorem at23 : Counter 3 23 := by
  apply direct (s:=word23)
  decide +kernel
end E612.Reed
