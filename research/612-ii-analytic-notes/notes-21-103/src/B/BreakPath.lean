import BreakWord
namespace E612.Break
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def due (j : Nat) := Harbor.cost 9 32 (u (3*j+4)) (u (3*j+5)) (u (3*j+6))
def bill : Nat → Int
| 0 => 0
| n+1 => bill n+due n

theorem marks : ∀ j : Fin 48, 2*(a (3*j.val+4)+a (3*j.val+3))<855 := by decide +kernel
theorem priceSum : bill 47 = -87 := by decide +kernel

theorem actual :
    855≤2*(a 1+a 0) ∧ 855≤2*(a 148+a 147) ∧
    single 9 32 (a 1) (a 2) (a 3) (u 1) (u 2) (u 3) = 106749/93184 ∧
    single 9 32 (a 147) (a 146) (a 145) (u 147) (u 146) (u 145) = 106749/93184 ∧
    rate 32*(35583/2002)=106749/93184 ∧ 
    (35583/2002:Rat) * 2-87= -51504/1001 ∧
    Pilot.top 9 32 392 24 ≤ 35583/2002 := by decide +kernel

theorem obstacle (g : Nat → Rat)
    (l : -35583/2002≤g 0) (e : g 47≤35583/2002)
    (step : ∀ j, j<47 → g j-g (j+1)≤(due j:Rat)) : False := by
  have path (j : Nat) (h : j≤47) : g 0 - g j ≤ (bill j:Rat) := by
    induction j with
    | zero => rw [bill];grind
    | succ j ih =>
      have := ih (by omega)
      have := step j (by omega);rw [bill];grind
  have z:=path 47 (by omega)
  rw [priceSum] at z
  grind

theorem noOld (f : Harbor.Price) : ¬Pilot.Valid 9 32 a u f := by
  intro h
  apply obstacle (fun j => f (a (3*j+4)) (a (3*j+3)))
  · change -35583/2002≤f 392 24
    have := (h.1 392 24 (by decide) (by decide) (by unfold Harbor.lit;decide)).1
    have := actual.2.2.2.2.2.2; grind
  · change f 24 392≤35583/2002
    have := (h.1 24 392 (by decide) (by decide) (by unfold Harbor.lit;decide)).2
    have := actual.2.2.2.2.2.2; grind
  intro j k
  have a0 : Harbor.mark 9 32 a (3*j+3) := marks ⟨j,by omega⟩
  have a1 : Harbor.mark 9 32 a (3*j+3+3) := by
    rw [show 3*j+3+3=3*(j+1)+3 by omega];exact marks ⟨j+1,by omega⟩
  have := h.2 (3*j+3) a0 a1
  simp only [show 3*(j+1)+4=3*j+7 by omega,show 3*(j+1)+3=3*j+6 by omega]
  exact this

end E612.Break
