import PairPeriod
import PairScore
import LargeFinal
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

theorem rankThree (h : 22≤t) (e : 74≤t ∨ t%5=2) : Counter 3 t := by
  obtain ⟨P,H,A,B,p,q,u,v,z,w,s⟩ := explicit h
  exact period s (deficit s e)

theorem combined {r : Int} (hr : 3≤r) (ht : 216≤t) : Counter r t := by
  by_cases e : r=3
  · subst r;exact rankThree (by omega) (.inl (by omega))
  exact allLarge (by omega) ht

end E612.Pairing
