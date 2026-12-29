import LoanPath
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {p' A B : Int}


theorem baseOuter (hr : 16≤r) (hq : 1≤q) (hw : 1≤w)
    (hm : 27*r-9≤2*(R+z)) (hS : R+z≤14*r-9) (hR : 1≤R)
    (e : y+z+R=27*r-9+w) (pair : q*z+w*y≤2*r*q*w)
    (side : 27*r-9≤2*(y+z)) (sz : z≤r) :
    (q:Rat)*g r y q*g r y q+2*w*g r z w*g r z w≤half 9 r y q z + U r z w := by
  have b := gap r z hw
  have h := gap r y hq
  obtain ⟨he,eq,_⟩:=scaling hr
  have sc {u v : Int} (t : u≤v) : (u:Rat)*eps r≤(v:Rat)*eps r :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have bp := scaledPair r z y w q (eps r) (X r z) (X r y)
      (Harbor.g r z w) (-(Harbor.g r y q)) (pos hw) (pos hq) (Rat.le_of_lt he)
      eq rfl rfl b (by grind) (by have := Rat.intCast_le_intCast.mpr pair;grind)
  have lo : 0≤2*(X r z+X r R)-27+9*eps r := by have := sc hm; unfold X;grind
  have l : 0≤2*(X r z+X r y)-27+9*eps r := by have := sc side;unfold X;grind
  have hb := show 0≤Harbor.g r z w+Harbor.g r y q by grind
  have po := pos hw; have po' := pos hq
  have m := mass (T:=9) (r:=r) (L:=y) (x:=z) (y:=R) (p:=w) (by omega) hr hw
  have := nn l hb
  have non : 0≤g r z w := Rat.le_of_mul_le_mul_left (c:=(w:Rat)) (by
    have := sc sz
    have := Rat.intCast_le_intCast.mpr hw
    unfold X at b;grind) po
  have := nn lo non
  unfold half at *
  grind

theorem largeW (hr : 16≤r) (hw : 2≤w) (hz : 1≤z) (sz : z≤r) :
    (2-X r z)*(2-X r z)≤2*w*g r z w*g r z w := by
  have b := gap r z (show 1≤w by omega)
  have po := pos (show 1≤w by omega)
  obtain ⟨he,eq,_⟩:=scaling hr
  have u : 2≤(w:Rat) := Rat.intCast_le_intCast.mpr hw
  have x : 0≤X r z := nn (Rat.le_of_lt (pos hz)) (Rat.le_of_lt he)
  have h : X r z ≤1 := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr sz) (Rat.le_of_lt he)
    unfold X;grind
  have t : 2-X r z≤2*g r z w := Rat.le_of_mul_le_mul_left (c:=(w:Rat)) (by
    have := nn (show 0≤(w:Rat)-2 by grind) x;grind) po
  have := nn (show 0≤(w:Rat)-2 by grind) (sq (g r z w))
  have := nn (show 0≤2*g r z w-(2-X r z) by grind) (show 0≤2*g r z w+(2-X r z) by grind)
  grind

theorem largeQ (hr : 16≤r) (hq : 20≤q) (h : 2*y≤27*r) :
    2≤(q:Rat)*g r y q*g r y q := by
  have b := gap r y (show 1≤q by omega)
  obtain ⟨he,eq,_⟩:=scaling hr
  have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt he)
  have := Rat.intCast_le_intCast.mpr hq
  have := nn (show 0≤(q:Rat) by grind) (sq (3*g r y q-1))
  unfold X at b;grind

theorem move (hr : 16≤r) (h1 : 1≤p') (h2 : p'≤p) (hx : 1≤x)
    (side : 27*r-9≤x+2*y) :
    part (lend r x) 9 r x y z p' q w ≤ part (lend r x) 9 r x y z p q w := by
  have po := pos h1
  have hp := pos (show 1≤p by omega)
  obtain ⟨he,eq,_⟩:=scaling hr
  have b := gap r x h1
  have d := gap r x (show 1≤p by omega)
  have x0 : 0≤X r x := nn (Rat.le_of_lt (pos hx)) (Rat.le_of_lt he)
  have e := Rat.intCast_le_intCast.mpr h2
  have ha : g r x p'≤g r x p := Rat.le_of_mul_le_mul_left (c:=(p:Rat)*p') (by
    have := nn (show 0≤(p:Rat)-p' by grind) x0
    have := congrArg (fun t => t*(p:Rat)) b
    have := congrArg (fun t => t*(p':Rat)) d
    grind) (Rat.mul_pos hp po)
  have ht : 0≤X r x+2*X r y-27+9*eps r := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr side) (Rat.le_of_lt he)
    unfold X;grind
  have := nn ht (show 0≤g r x p-g r x p' by grind)
  have := congrArg (fun t => t*g r x p) d
  have := congrArg (fun t => t*g r x p') b
  unfold part edge half lend;split <;> grind
end E612.Bridge
