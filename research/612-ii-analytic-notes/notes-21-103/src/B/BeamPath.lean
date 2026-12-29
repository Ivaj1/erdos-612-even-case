import BeamWord
namespace E612.Fork
open Endpoint Harbor HalfCore Bridge
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

open Link

theorem marks : ∀ j : Fin 50, sector 32 (a (3*j.val+4)) (a (3*j.val+3)) := by
  unfold sector; decide +kernel

theorem path : segment (chooseMark 32 a) 3 49 := by
  intro j l
  have b := marks ⟨j,by omega⟩
  have d := marks ⟨j+1,by omega⟩
  dsimp only at b d
  unfold Link.edge chooseMark
  rw [show 3+3*j+3+1=3*(j+1)+4 by omega,show 3+3*j+3=3*(j+1)+3 by omega,
    show 3+3*j+1=3*j+4 by omega,show 3+3*j=3*j+3 by omega]
  exact ⟨b,d⟩

theorem priceSum : charge (fee 32 u) 3 49 = -35 := by decide +kernel

theorem extra :
    ¬sector 32 (a 1) (a 0) ∧ ¬sector 32 (a 154) (a 153) ∧
    part (lend 32 (a 1)) 9 32 (a 1) (a 2) (a 3) (u 1) (u 2) (u 3) = rate 32*(377/22) ∧
    part (lend 32 (a 153)) 9 32 (a 153) (a 152) (a 151) (u 153) (u 152) (u 151) = rate 32*(377/22) ∧
    (377/22:Rat)*2-35 = -8/11 ∧
    entryBank 32 a 3=60233/4096 ∧ exitBank 32 a 150=60233/4096 ∧
    Beam.fundIn 32 a 3=37/2 ∧ Beam.fundOut 32 a 150=37/2 := by
  unfold sector;decide +kernel

theorem broken : ¬OpenCase 32 a u 157 := by
  intro g
  have b : chooseMark 32 a 3 := marks ⟨0,by decide⟩
  have v := g 0 49 (by decide) extra.1 b path extra.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change 0≤entryBank 32 a 3+charge (fee 32 u) 3 49+exitBank 32 a 150 at v
  rw [priceSum,extra.2.2.2.2.2.1,extra.2.2.2.2.2.2.1] at v
  grind

theorem fixed : Beam.fundIn 32 a 3 + charge (fee 32 u) 3 49 + Beam.fundOut 32 a 150 = 2 := by
  rw [priceSum,extra.2.2.2.2.2.2.2.1,extra.2.2.2.2.2.2.2.2]
  decide +kernel

end E612.Fork
