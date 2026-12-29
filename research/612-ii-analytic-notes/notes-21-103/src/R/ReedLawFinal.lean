import ReedLaw
import ReedAt24
import ReedAt26
import ReedAt28
import ReedAt31
import ReedAt31short
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

theorem combined (ht : 22≤t) (e23 : t≠23) (e25 : t≠25) : Counter 3 t := by
  by_cases a : 32≤t
  · exact family a
  by_cases a24 : t=24
  · subst t;exact at24
  by_cases a26 : t=26
  · subst t;exact at26
  by_cases a28 : t=28
  · subst t;exact at28
  by_cases a31 : t=31
  · subst t;exact at31
  exact additional (by omega)
end E612.Reed
