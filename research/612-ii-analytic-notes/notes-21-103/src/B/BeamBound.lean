import BeamMajor
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {P Q W X Y Z e t J T D U V m : Rat}

def V0 (Q Z e : Rat) := 27/2+(Q-9/2)*e-Z
def enoughP (P Q W Z e : Rat) : Prop :=
  (V0 Q Z e)*(V0 Q Z e) ≤ P*(1+e)*(P*(1-e)+2*(Q+W)-29+15*e-Z)

theorem typical (hq : 7≤q) (hp : 1≤P) (hw : 1≤W)
    (he : 0≤e) (ee : 16*e≤1) (hz : 0≤Z) (zz : Z≤2)
    (hm : 28≤P+q+W) (pc : 29≤P+q+W ∨ 2≤W)
    (qs : q=12 → Z≤1 ∨ 2≤W)
    (tr : X+Y+Z=27+((q:Rat)-9)*e)
    (side : Y≤27/2+(P-9/2)*e) (lower : 13+e≤Y)
    (contact : (q:Rat)*X≤P*(2*q-Y)) :
    enoughP P q W Z e := by
  have hq' := pos (show 1≤q by omega)
  have hp' : 0≤P := by grind
  have q0 := Rat.intCast_le_intCast.mpr hq
  have v : 0≤V0 q Z e := by
    have := nn (show 0≤(q:Rat)-9/2 by grind) he
    unfold V0;grind
  have e0 : (q:Rat)*V0 q Z e≤P*(2*q-13-e+q*e) := by
    have := nn hp' (show 0≤Y-13-e by grind)
    have := nn (Rat.le_of_lt hq') (show 0≤X+P*e-V0 q Z e by unfold V0;grind)
    grind
  obtain ⟨i,j⟩ := regular he ee hm hw pc
  have k (l : q=12) : Z≤1 ∨ 2*e≤excess P q W e := by
    rcases qs l with t|t
    · exact Or.inl t
    exact Or.inr (j t)
  have t := trim hq he ee hz zz i k (V:=V0 q Z e) rfl
  have h := Rat.mul_le_mul_of_nonneg_right e0 v
  have u := Rat.mul_le_mul_of_nonneg_left t hp'
  unfold enoughP
  apply Rat.le_of_mul_le_mul_left (c:=(q:Rat)) _ hq'
  unfold excess V0 at u
  unfold V0 at h
  unfold V0
  grind
end E612.Beam
