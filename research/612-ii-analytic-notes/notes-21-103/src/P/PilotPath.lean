import PilotWord
import SprayPath
namespace E612.Pilot
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def due (j : Nat) := Harbor.cost 9 25 (u (3*j+1)) (u (3*j+2)) (u (3*j+3))
def bill : Nat → Int
| 0 => 0
| n+1 => bill n+due n

theorem marks : ∀ j : Fin 37, 2*(a (3*j.val+1)+a (3*j.val))<666 := by decide +kernel
theorem priceSum : bill 36 = -16 := by decide +kernel

theorem balance18 :
    top 9 18 218 3=459493/14256 ∧ top 9 18 220 3=112081/4752 := by decide +kernel

theorem balance :
    Spray.top 9 25 301 18=168/25 ∧ top 9 25 301 18=6618/625 := by decide +kernel

theorem obstacle (g : Nat → Rat)
    (l : -Spray.top 9 25 301 18≤g 0) (e : g 36≤Spray.top 9 25 301 18)
    (step : ∀ j, j<36 → g j-g (j+1)≤(due j:Rat)) : False := by
  have path (j : Nat) (h : j≤36) : g 0 - g j ≤ (bill j:Rat) := by
    induction j with
    | zero => rw [bill];grind
    | succ j ih =>
      have := ih (by omega)
      have := step j (by omega);rw [bill];grind
  have z:=path 36 (by omega)
  rw [priceSum] at z
  rw [balance.1] at l
  rw [balance.1] at e
  grind

theorem noOld (f : Harbor.Price) : ¬Spray.Valid 9 25 a u f := by
  intro h
  apply obstacle (fun j => f (a (3*j+1)) (a (3*j)))
  · exact (h.1 301 18 (by decide) (by decide) (by unfold Harbor.lit;decide)).1
  · exact (h.1 18 301 (by decide) (by decide) (by unfold Harbor.lit;decide)).2
  intro j k
  have a0 : Harbor.mark 9 25 a (3*j) := marks ⟨j,by omega⟩
  have a1 : Harbor.mark 9 25 a (3*j+3) := by
    rw [show 3*j+3=3*(j+1) by omega];exact marks ⟨j+1,by omega⟩
  have := h.2 (3*j) a0 a1
  simp only [show 3*(j+1)=3*j+3 by omega]
  exact this

theorem offset :
    Spray.top 9 25 301 18+(bill 36:Rat)+Spray.top 9 25 301 18 = -64/25 ∧
    top 9 25 301 18+(bill 36:Rat)+top 9 25 301 18 = 3236/625 := by
  rw [priceSum,balance.1,balance.2]
  decide +kernel
end E612.Pilot
