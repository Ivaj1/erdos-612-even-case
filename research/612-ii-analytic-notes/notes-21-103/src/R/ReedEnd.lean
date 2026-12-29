import ReedLawFinal
import ReedAt23
import ReedAt25
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

theorem negative (ht : 22 ≤ t) : Counter 3 t := by
  by_cases a : t = 23
  · subst t;exact at23
  by_cases b : t = 25
  · subst t;exact at25
  exact combined ht a b
end E612.Reed
