import DeltaLow
import DeltaMid
import DeltaHigh
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem admissible (d : Data r t n P b H C j K M e F) : fits r n P b H C j K M e := by
  have :=d.count.range
  rcases d.count.count with ⟨a,l,g,rfl⟩|⟨a,l,i,u,k,q⟩
  · exact wide d a l g
  rcases q with ⟨rfl,z,rfl⟩|⟨rfl,z,rfl⟩|⟨rfl,z,rfl⟩|⟨rfl,z,rfl⟩|⟨z,rfl⟩
  · exact line16 d (by omega) z
  · exact line19 d z (by omega)
  · exact line24 d (by omega) z
  · exact line26 d z (by omega)
  rcases (show n=4 ∨ n=5 ∨ n=6 by omega) with rfl|rfl|rfl
  · exact line34 d (by omega) (by omega)
  · exact line44 d (by omega) (by omega)
  exact line54 d (by omega) (by omega)

theorem from58 (hr : 16≤r) (ht : 58≤t) : Counter r t := by
  obtain ⟨n,K,f⟩:=plan hr
  obtain ⟨P,b,H,C,j,M,e,F,d⟩:=run f ht
  exact finish d (admissible d)
end E612.Delta
