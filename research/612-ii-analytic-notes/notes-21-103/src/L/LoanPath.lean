import LoanWord
namespace E612.Loan
open Endpoint Harbor HalfCore Bridge
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def due (j : Nat) := Harbor.cost 9 32 (u (3*j+4)) (u (3*j+5)) (u (3*j+6))
def bill : Nat → Int
| 0 => 0
| n+1 => bill n+due n

theorem marks : ∀ j : Fin 50, sector 32 (a (3*j.val+4)) (a (3*j.val+3)) := by unfold sector;decide +kernel
theorem priceSum : bill 49 = -33 := by decide +kernel

theorem actual :
    ¬sector 32 (a 1) (a 0) ∧ ¬sector 32 (a 154) (a 153) ∧
    single 9 32 (a 1) (a 2) (a 3) (u 1) (u 2) (u 3) = rate 32*(10501/660) ∧
    single 9 32 (a 153) (a 152) (a 151) (u 153) (u 152) (u 151) = rate 32*(10501/660) ∧
    part (lend 32 (a 1)) 9 32 (a 1) (a 2) (a 3) (u 1) (u 2) (u 3) = rate 32*(3793/165) ∧
    part (lend 32 (a 153)) 9 32 (a 153) (a 152) (a 151) (u 153) (u 152) (u 151) = rate 32*(3793/165) ∧
    (10501/660:Rat)*2-33 = -389/330 ∧ (3793/165:Rat)*2-33 = 2141/165 := by
  unfold sector;decide +kernel

theorem cover : ∃ g : Nat → Rat,
    -3793/165 ≤ g 0 ∧ g 49 ≤3793/165 ∧
    ∀ j, j<49 → g j-g (j+1)≤(due j:Rat) := by
  refine ⟨fun j => -3793/165 - (bill j:Rat),?_,?_,?_⟩
  · dsimp only;rw [bill];grind
  · dsimp only;rw [priceSum];grind
  intro j _
  dsimp only;rw [bill];grind

end E612.Loan
