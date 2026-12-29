import BridgeCycle
import MesaBounds
namespace E612.Mesa
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g : Nat → Rat}


theorem edgeReduce (hr : 65≤r) (hq : 1≤q) (hw : 1≤w)
    (hm : 21*r-7≤2*(R+z)) (hS : 7*(R+z)≤75*r+77) (hR : 1≤R)
    (e : y+z+R=21*r-7+w) (pair : q*z+w*y≤2*r*q*w)
    (side : 21*r-7≤2*(y+z)) :
    0≤half 7 r y q z + U r z w := by
  have b := gap r z hw
  have h := gap r y hq
  obtain ⟨he,eq,_⟩:=scaling (show 16≤r by omega)
  have sc {u v : Int} (t : u≤v) : (u:Rat)*eps r≤(v:Rat)*eps r :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have bp := scaledPair r z y w q (eps r) (X r z) (X r y)
      (Harbor.g r z w) (-(Harbor.g r y q)) (pos hw) (pos hq) (Rat.le_of_lt he)
      eq rfl rfl b (by grind) (by have := Rat.intCast_le_intCast.mpr pair;grind)
  have lo : 0≤2*(X r z+X r R)-21+7*eps r := by have := sc hm; unfold X;grind
  have l : 0≤2*(X r z+X r y)-21+7*eps r := by have := sc side;unfold X;grind
  have hb := show 0≤Harbor.g r z w+Harbor.g r y q by grind
  have po := pos hw; have po' := pos hq
  have m := mass (T:=7) (r:=r) (L:=y) (x:=z) (y:=R) (p:=w) (by omega) (by omega) hw
  have := nn l hb

  have h1 := congrArg (fun j => j*(q:Rat)) eq
  have h2 := congrArg (fun j => j*(w:Rat)) eq
  by_cases no : Harbor.g r z w < 0
  · have vz : r*w<z := by
      by_cases t : z≤r*w
      · have := sc t
        have := Rat.mul_pos po (show 0< -Harbor.g r z w by grind)
        unfold X at b
        grind
      omega
    have v : 1≤q*r-y := by
      by_cases t : q*r-y≤0
      · have := Int.mul_le_mul_of_nonneg_left t (show 0≤w by omega)
        have := Int.mul_le_mul_of_nonneg_left (show 1≤z-r*w by omega) (show 0≤q by omega)
        grind
      omega
    have qq : 11≤q := by
      by_cases t : q≤10
      · have := Int.mul_le_mul_of_nonneg_right t (show 0≤r by omega);omega
      omega
    have ww : w≤10 := by
      by_cases t : 11≤w
      · have := Int.mul_le_mul_of_nonneg_left t (show 0≤r by omega);omega
      omega
    have := Int.mul_le_mul_of_nonneg_right qq (show 0≤r by omega)
    by_cases large : q≤2*w
    · have f := sc (show 2*(R+z)-(21*r-7)≤2*(q*r-y) by omega)
      have e0 : 2*(X r z+X r R)-21+7*eps r≤2*(q:Rat)*Harbor.g r y q := by unfold X at *;grind
      have := nn (show 0≤-Harbor.g r z w by grind) (show 0≤2*(q:Rat)*Harbor.g r y q-(2*(X r z+X r R)-21+7*eps r) by grind)
      have := nn (Rat.le_of_lt po') (sq (Harbor.g r y q+Harbor.g r z w))
      have := Rat.intCast_le_intCast.mpr large
      have := nn (show 0≤2*(w:Rat)-q by grind) (sq (Harbor.g r z w))
      unfold half at *;grind
    have j : 2*(R+z)-(21*r-7)≤q*r-y := by
      by_cases lq : q=11
      · omega
      have := Int.mul_le_mul_of_nonneg_right (show 12≤q by omega) (show 0≤r by omega)
      omega
    have f := sc j
    have e0 : 2*(X r z+X r R)-21+7*eps r≤(q:Rat)*Harbor.g r y q := by unfold X at *;grind
    have := nn (show 0≤-Harbor.g r z w by grind) (show 0≤(q:Rat)*Harbor.g r y q-(2*(X r z+X r R)-21+7*eps r) by grind)
    have := nn (show 0≤(q:Rat)*Harbor.g r y q by grind) hb
    have := nn (Rat.le_of_lt po) (sq (Harbor.g r z w))
    unfold half at *;grind
  have := nn lo (show 0≤Harbor.g r z w by grind)
  have := nn (Rat.le_of_lt po) (sq (Harbor.g r z w))
  have := nn (Rat.le_of_lt po') (sq (Harbor.g r y q))
  unfold half at *;grind

end E612.Mesa
