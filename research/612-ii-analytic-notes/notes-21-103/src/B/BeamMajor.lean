import OtherWord
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {P Q W X Y Z e t J T D U V m : Rat}

def excess (P Q W e : Rat) := (P+Q+W-29)*(1-e)+(W-1)*(1+e)

theorem regular (h : 0≤e) (he : 16*e≤1)
    (hm : 28≤P+Q+W) (hw : 1≤W)
    (pc : 29≤P+Q+W ∨ 2≤W) :
    0≤excess P Q W e ∧ (2≤W → 2*e≤excess P Q W e) := by
  have a := nn (show 0≤P+Q+W-28 by grind) (show 0≤1-e by grind)
  have b := nn (show 0≤W-1 by grind) (show 0≤1+e by grind)
  have t (v : 2≤W) := nn (show 0≤W-2 by grind) (show 0≤1+e by grind)
  unfold excess
  rcases pc with v|v
  · have := nn (show 0≤P+Q+W-29 by grind) (show 0≤1-e by grind)
    exact ⟨by grind,fun k => by have := t k;grind⟩
  have := t v;grind

theorem floorQ (hq : 7≤q) (he : 0≤e) (ee : 16*e≤1)
    (hz : 0≤Z) (zz : Z≤2) (hm : 0≤m)
    (minor : q=12 → Z≤1 ∨ 2*e≤m) :
    0≤((q:Rat)-13)*(q-13)+13/2+(q-13)*Z-(129*(q:Rat)/32+47)*e+q*m := by
  have q0 := Rat.intCast_le_intCast.mpr hq
  have := nn (show 0≤(q:Rat) by grind) hm
  have := nn (show 0≤129*(q:Rat)/32+47 by grind) (show 0≤1-16*e by grind)
  by_cases l : q≤11
  · have := Rat.intCast_le_intCast.mpr l
    have := nn (show 0≤13-(q:Rat) by grind) (show 0≤2-Z by grind)
    have := nn (show 0≤13-(q:Rat) by grind) (show 0≤11-(q:Rat) by grind)
    grind
  by_cases k : q=12
  · subst q;rcases minor rfl with v|v <;> grind
  have := Rat.intCast_le_intCast.mpr (show 13≤q by omega)
  have := nn (show 0≤(q:Rat)-13 by grind) hz
  have := Rat.intCast_le_intCast.mpr (show 0≤(q-13)*(q-14) by
    by_cases j : q=13
    · rw [j];decide
    exact Int.mul_nonneg (by omega) (by omega))
  grind

theorem trim (hq : 7≤q) (he : 0≤e) (ee : 16*e≤1)
    (hz : 0≤Z) (zz : Z≤2) (hm : 0≤m)
    (minor : q=12 → Z≤1 ∨ 2*e≤m)
    (vv : V=27/2+((q:Rat)-9/2)*e-Z) :
    ((q:Rat)-13-e)*V ≤ (q:Rat)*(1+e)*((q:Rat)-25/2-17*e/2+m) := by
  have q0 := Rat.intCast_le_intCast.mpr hq
  have a := floorQ hq he ee hz zz hm minor
  have qe := nn (show 0≤(q:Rat) by grind) he
  have := nn qe hm
  have := nn qe (show 0≤1-16*e by grind)
  have := nn (show 0≤(q:Rat)-9/2 by grind) he
  have := nn he (show 0≤V-23/2 by grind)
  have := congrArg (fun t => t*(q:Rat)) vv
  have := congrArg (fun t => t*e) vv
  grind

end E612.Beam
