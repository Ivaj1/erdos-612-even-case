import HarborBasic
namespace E612.Harbor
open Endpoint
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J t C : Rat}

theorem upper (hp : 1≤p) (hw : 1≤w) (hq : 6≤q) (he : 0≤e) (ee : 16*e≤1)
    (vp : v≤p*e) (qh : 3*t+1≤2*q)
    (hh : 0≤h) (h1 : Y=q*(1+h)) (vy : v=Y-3*t/2+t*e/2)
    (ty : Types t C) (sum : 3*t+1≤p+q+w)
    (pay : p+q+w-3*t-(q-t)*e+(3*t-2*q-(q+t-4)*e)*h+3*h*h≤2*J) :
    Lower t C p q w J := by
  have th : 7≤t ∧ t≤9 := by unfold Types at ty;grind
  have a := nn (show 0≤q by grind) hh
  have k : 0≤p-t/2 := by
    by_cases u : p<t/2
    · have := nn (show 0≤t/2-p by grind) he;grind
    grind
  have := nn k (show 0≤1-16*e by grind)
  have := nn (show 0≤q-t by grind) (show 0≤1-16*e by grind)
  have := nn (show 0≤q+t-4 by grind) (nn (show 0≤1-16*e by grind) hh)
  have := nn (show 0≤q by grind) hh
  have := nn (show 0≤3*t by grind) hh
  have := nn (show 0≤q-t+4 by grind) hh
  have := sq h
  unfold Types at ty;unfold Lower;grind

theorem tie (he : 0≤e) (ee : 16*e≤1) (hh : 0≤h)
    (sum : 13≤p+w)
    (pay : p+12+w-24-4*e+(-16)*e*h+3*h*h≤2*J) :
    Lower 8 12 p 12 w J := by
  have := sq (6*h-1)
  have := nn (show 0≤1-16*e by grind) hh
  unfold Lower;grind

theorem lowerSide {k : Int} (hq : 6≤k) (kq : q=(k:Rat))
    (he : 0≤e) (ee : 16*e≤1)
    (pv : 3*e≤2*v) (h2 : h≤1) (qh : 2*q≤3*t-1)
    (hh : 0≤h) (h1 : Y=q*(1+h)) (vy : v=Y-3*t/2+t*e/2)
    (ty : Types t C) (sum : 3*t+1≤p+q+w)
    (pay : p+q+w-3*t-(q-t)*e+(3*t-2*q-(q+t-4)*e)*h+3*h*h≤2*J) :
    Lower t C p q w J := by
  have := nn (show 0≤1-16*e by grind) hh
  have := sq h
  have up : k≤13 := by
    apply Rat.intCast_le_intCast.mp
    unfold Types at ty;grind
  subst q
  unfold Lower
  rcases ty with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind

end E612.Harbor
