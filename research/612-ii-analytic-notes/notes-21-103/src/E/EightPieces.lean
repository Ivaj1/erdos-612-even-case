import EightZero
import EightFinal
namespace E612.Eight
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def slope (p q w : Int) (c d : Rat) := c*((q:Rat)-w)-d*((q:Rat)-p)
def baseSlope (r p q w : Int) (f : Rat) :=
  ((p:Rat)+w-2*q)/3+((r:Rat)-1/3)*f
def neutral (B c d : Rat) :=
  0≤d ∧ (B<1 → 4*c≤d) ∧ (1≤B → B<2 → 11*c≤4*d) ∧
  (2≤B → B<3 → 2*c≤d) ∧ (3≤B → 3*c≤2*d)
theorem zeroBand (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : p+q+w=24) (g : neutral B c d) : slope p q w c d≤0 := by
  have wB := (zeroSector s v h).2.1
  have q1 := (short s).l13 (by omega)
  have hp:=s.hp;have hw:=s.hw
  have sel (i : Int) (a : (i:Rat)≤B) : i<w := by
    by_cases o : w≤i
    · have := Rat.intCast_le_intCast.mpr o;grind
    omega
  obtain ⟨d0,d1,d2,d3,d4⟩ := g
  have b := Rat.intCast_le_intCast.mpr (show p≤q by omega)
  have a := Rat.intCast_le_intCast.mpr (show w≤q by omega)
  unfold slope
  by_cases t : c≤0
  · have := nn (show 0≤-c by grind) (show 0≤(q:Rat)-w by grind)
    have := nn d0 (show 0≤(q:Rat)-p by grind)
    grind
  have c0 : 0≤c := by grind
  have zp : 0≤(q:Rat)-p := by grind
  by_cases f1 : B<1
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show q-w≤4*(q-p) by omega)) c0
    have := nn (show 0≤d-4*c by have := d1 f1;grind) zp;grind
  have := sel 1 (by grind)
  by_cases f2 : B<2
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show 4*(q-w)≤11*(q-p) by omega)) c0
    have := nn (show 0≤4*d-11*c by have := d2 (by grind) f2;grind) zp;grind
  have := sel 2 (by grind)
  by_cases f3 : B<3
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show q-w≤2*(q-p) by omega)) c0
    have := nn (show 0≤d-2*c by have := d3 (by grind) f3;grind) zp;grind
  have := sel 3 (by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show 2*(q-w)≤3*(q-p) by omega)) c0
  have := nn (show 0≤2*d-3*c by have := d4 (by grind);grind) zp;grind

inductive Facet (r L x y z R p q w : Int) : Rat → Prop
 | band {k A B c d : Rat} (place : Position r x L p q w k A B) (high : Rates c d)
    (zero : neutral B c d)
    (red : p+q+w<24 → (24-(p:Rat)-q-w)+c*((q:Rat)-w)≤d*((q:Rat)-p)) :
    Facet r L x y z R p q w (slope p q w c d)
 | outside {k A B a d : Rat} (place : Position r x L p q w k A B) (live : 24≤p+q+w)
    (notOne : p+q+w=24 → B≠1) (f : tilts A B a d) : Facet r L x y z R p q w (slope p q w a d)
 | none (live : 24≤p+q+w) : Facet r L x y z R p q w 0

theorem dominance (s : Step r L x y z R p q w) (g : Facet r L x y z R p q w a) :
    a≤(p:Rat)+q+w-24 := by
  cases g with
  | @band k A B c d j a b l =>
    unfold slope
    by_cases u : 1≤p+q+w-24
    · have := payRate (short s) rfl u s.hw a;grind
    by_cases h : p+q+w=24
    · have := zeroBand s j h b
      have := congrArg (fun x : Int => (x:Rat)) h
      unfold slope at *;grind
    have := l (by omega);grind
  | outside j live no f =>
    by_cases z : p+q+w=24
    · have := zeroOuter s j z f (no z)
      have := congrArg (fun x : Int => (x:Rat)) z
      unfold slope;grind
    exact nearPaid s j (by omega) f
  | none j => have := Rat.intCast_le_intCast.mpr j;grind
end E612.Eight
