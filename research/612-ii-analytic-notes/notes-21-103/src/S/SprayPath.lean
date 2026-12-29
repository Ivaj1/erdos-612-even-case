import SprayWord
namespace E612.Spray
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def due (j : Nat) := Harbor.cost 9 18 (u (3*j+1)) (u (3*j+2)) (u (3*j+3))
def bill : Nat → Int
| 0 => 0
| n+1 => bill n+due n

theorem marks : ∀ j : Fin 27, 2*(a (3*j.val+1)+a (3*j.val))<477 := by decide +kernel
theorem priceSum : bill 26 = -38 := by decide +kernel

theorem balance :
    Water.top 9 18 218 3=221/12 ∧ Water.top 9 18 220 3=1343/84 ∧
    top 9 18 218 3=13277/540 ∧ top 9 18 220 3=8687/540 := by decide +kernel

theorem obstacle (g : Nat → Rat)
    (l : -Water.top 9 18 218 3≤g 0) (e : g 26≤Water.top 9 18 220 3)
    (step : ∀ j, j<26 → g j-g (j+1)≤(due j:Rat)) : False := by
  have path (j : Nat) (h : j≤26) : g 0 - g j ≤ (bill j:Rat) := by
    induction j with
    | zero => rw [bill];grind
    | succ j ih =>
      have := ih (by omega)
      have := step j (by omega);rw [bill];grind
  have z:=path 26 (by omega)
  rw [priceSum] at z
  rw [balance.1] at l
  rw [balance.2.1] at e
  grind

theorem noOld (f : Harbor.Price) : ¬Water.Valid 9 18 a u f := by
  intro h
  apply obstacle (fun j => f (a (3*j+1)) (a (3*j)))
  · exact (h.1 218 3 (by decide) (by decide) (by unfold Harbor.lit;decide)).1
  · exact (h.1 3 220 (by decide) (by decide) (by unfold Harbor.lit;decide)).2
  intro j k
  have a0 : Harbor.mark 9 18 a (3*j) := marks ⟨j,by omega⟩
  have a1 : Harbor.mark 9 18 a (3*j+3) := by
    rw [show 3*j+3=3*(j+1) by omega];exact marks ⟨j+1,by omega⟩
  have := h.2 (3*j) a0 a1
  simp only [show 3*(j+1)=3*j+3 by omega]
  exact this

theorem offset :
    Water.top 9 18 218 3+(bill 26:Rat)+Water.top 9 18 220 3 = -151/42 ∧
    top 9 18 218 3+(bill 26:Rat)+top 9 18 220 3 = 361/135 := by
  rw [priceSum,balance.1,balance.2.1,balance.2.2.1,balance.2.2.2]
  decide +kernel
end E612.Spray
