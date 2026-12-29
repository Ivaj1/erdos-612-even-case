import RimWord
namespace E612.Rim
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def due (j : Nat) := Harbor.cost 9 32 (u (3*j+4)) (u (3*j+5)) (u (3*j+6))
def bill : Nat → Int
| 0 => 0
| n+1 => bill n+due n

theorem marks : ∀ j : Fin 50, 2*(a (3*j.val+4)+a (3*j.val+3))≤856 := by decide +kernel
theorem priceSum : bill 49 = -33 := by decide +kernel

theorem actual :
    856<2*(a 1+a 0) ∧ 856<2*(a 154+a 153) ∧
    single 9 32 (a 1) (a 2) (a 3) (u 1) (u 2) (u 3) = 7039/5824 ∧
    single 9 32 (a 153) (a 152) (a 151) (u 153) (u 152) (u 151) = 7039/5824 ∧
    rate 32*(56312/3003)=7039/5824 ∧ 
    (56312/3003:Rat) * 2-33= 13525/3003 := by decide +kernel

theorem cover : ∃ g : Nat → Rat,
    -56312/3003 ≤ g 0 ∧ g 49 ≤56312/3003 ∧
    ∀ j, j<49 → g j-g (j+1)≤(due j:Rat) := by
  refine ⟨fun j => -56312/3003 - (bill j:Rat),?_,?_,?_⟩
  · dsimp only;rw [bill];grind
  · dsimp only;rw [priceSum];grind
  intro j _
  dsimp only;rw [bill];grind

end E612.Rim
