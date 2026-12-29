import ReedDirect
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def word25 : List Int := [
  12, 26, 176, 42, 3, 157, 80, 2, 119, 119, 2, 80,
  157, 3, 42, 176, 26, 12, 168, 62, 1, 138, 101, 1,
  99, 140, 1, 60, 169, 14, 24, 174, 46, 3, 153, 84,
  2, 115, 123, 2, 76, 160, 4, 38, 178, 29, 8, 167,
  67, 1, 133, 106, 1, 94, 145, 1, 55, 172, 16, 20,
  174, 50, 1, 150, 89, 1, 111, 128, 1, 72, 163, 6,
  34, 177, 34, 6, 163, 72, 1, 128, 111, 1, 89, 150,
  1, 50, 174, 20, 16, 172, 55, 1, 145, 94, 1, 106,
  133, 1, 67, 166, 9, 30, 176, 38, 5, 160, 75, 3,
  123, 115, 1, 85, 153, 3, 46, 174, 24, 14, 169, 60,
  1, 140, 99, 1, 101, 138, 1, 62, 168]

theorem at25 : Counter 3 25 := by
  apply direct (s:=word25)
  decide +kernel
end E612.Reed
