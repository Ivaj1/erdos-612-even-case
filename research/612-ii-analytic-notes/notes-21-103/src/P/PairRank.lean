import PairBox
import PairArc
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

theorem ranks (s : Params t P H A B p q u v z w) :
    rank t (cell H H) 1 ∧ rank t (cell A p) 2 ∧
    rank t (cell (8*t-H+p-A) q) 4 ∧ rank t (cell B u) 2 ∧
    rank t (cell (8*t-H+u-B) v) 4 ∧ rank t (cell z w) 2 := by
  have n := facts s; have h := n.low
  have l := lower n;have c := classes n
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply amount <;> omega

theorem outerRanks (s : Params t P H A B p q u v z w)
    (d : x=A+(P-H) ∨ x=A+2*(P-H) ∨ x=B+(P-H)) :
    rank t (cell x P) 5 ∧ rank t (cell (8*t+P-H-x) P) 5 := by
  have n := facts s;have h := n.low;have l := (lower n).2.2.1
  have c := outside n x d
  constructor <;> apply amount <;> omega
end E612.Pairing
