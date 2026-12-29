import BeamBound
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {P Q W X Y Z e t J T D U V m : Rat}

theorem cutoff (q : Rat) (hq : 17≤q) (he : 0≤e)
    (tr : X+Y+Z=27+(q-9)*e)
    (side : Y≤27/2+(27-q-9/2)*e)
    (contact : q*X≤(27-q)*(2*q-Y))
    (last : q*Z≤2*q-Y) : False := by
  have := nn (show 0≤2*q-28 by grind) (show 0≤27/2+(27-q-9/2)*e-Y by grind)
  have := congrArg (fun t => q*t) tr
  have := sq (q-17)
  have := nn he (sq (q-17))
  have := nn he (show 0≤q-17 by grind)
  grind

theorem increase (hp : 1≤P) (h : P≤15) (hq : 12≤Q)
    (he : 0≤e) (ee : 16*e≤1) (u : U≤Z) (zz : Z≤2) (lo : enoughP P Q 1 U e) :
    enoughP P Q 1 Z e := by
  have := nn (show 0≤Q-9/2 by grind) he
  have := nn (show 0≤15-P by grind) he
  have := nn (show 0≤Z-U by grind)
    (show 0≤V0 Q U e+V0 Q Z e-P*(1+e) by unfold V0;grind)
  unfold enoughP at lo ⊢
  unfold V0 at *
  grind

theorem corner (hq : 12≤q) (hp : 1≤P) (eq : P+q=27)
    (he : 0≤e) (ee : 16*e≤1) (zz : Z≤2)
    (tr : X+Y+Z=27+((q:Rat)-9)*e)
    (side : Y≤27/2+(P-9/2)*e) (bound : 27/2-7*e/2-Z/2≤Y)
    (contact : (q:Rat)*X≤P*(2*q-Y)) (last : (q:Rat)*Z≤2*q-Y) :
    enoughP P q 1 Z e := by
  have qq := Rat.intCast_le_intCast.mpr hq
  have q1 : q≤16 := by
    by_cases l : 17≤q
    · have pe : P=27-(q:Rat) := by grind
      rw [pe] at contact side
      exact False.elim (cutoff q (Rat.intCast_le_intCast.mpr l) he tr side contact last)
    omega
  have b := nn he (show 0≤1-16*e by grind)
  rcases (show q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 by omega) with rfl|rfl|rfl|rfl|rfl
  · have pval : P=15 := by grind
    subst P
    apply increase (U:=(3+17*e)/9) hp (by grind) qq he ee (by grind) zz
    unfold enoughP V0;grind
  · have pval : P=14 := by grind
    subst P
    apply increase (U:=(1+97*e)/27) hp (by grind) qq he ee (by grind) zz
    unfold enoughP V0;grind
  · have pval : P=13 := by grind
    subst P
    apply increase (U:=(1+123*e)/28) hp (by grind) qq he ee (by grind) zz
    unfold enoughP V0;grind
  · have pval : P=12 := by grind
    subst P
    apply increase (U:=(3+45*e)/10) hp (by grind) qq he ee (by grind) zz
    unfold enoughP V0;grind
  · have pval : P=11 := by grind
    subst P
    apply increase (U:=(25+159*e)/32) hp (by grind) qq he ee (by grind) zz
    unfold enoughP V0;grind
end E612.Beam
