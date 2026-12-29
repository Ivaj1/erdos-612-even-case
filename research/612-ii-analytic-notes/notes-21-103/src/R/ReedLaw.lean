import ReedPlain
import ReedTwo
import ReedThree
import ReedFour
import ReedLow
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

theorem family (ht : 32≤t) : Counter 3 t := by
  let P:=8*t/5
  have a : 5*P≤8*t ∧ 8*t≤5*P+4 := by unfold P;omega
  have v:=beyond ht
  by_cases b : 8*t≤5*P+1
  · exact obtainWord (plain (Or.inl v) ⟨a.1,b⟩)
  by_cases e : 8*t=5*P+2
  · exact obtainWord (two (Or.inl v) e)
  by_cases e0 : 8*t=5*P+3
  · exact obtainWord (three v e0)
  by_cases f : 43≤t
  · exact obtainWord (four ⟨v,f⟩ (P:=P) (by omega))
  exact obtainWord (low ⟨v,by omega⟩ (P:=P) (by omega))

theorem additional (ht : t=22 ∨ t=27 ∨ t=29 ∨ t=30) : Counter 3 t := by
  by_cases a : t=29
  · exact obtainWord (two (P:=46) (Or.inr ⟨a,rfl⟩) (by omega))
  exact obtainWord (plain (P:=8*t/5) (Or.inr ⟨by omega,rfl⟩) (by omega))
end E612.Reed
