import BridgeHalf
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g : Nat → Rat}


theorem edgeReduce (hr : 16≤r) (hq : 1≤q) (hw : 1≤w)
    (hm : 27*r-9≤2*(R+z)) (hS : R+z≤14*r-9) (hR : 1≤R)
    (e : y+z+R=27*r-9+w) (pair : q*z+w*y≤2*r*q*w)
    (side : 27*r-9≤2*(y+z)) :
    0≤half 9 r y q z + U r z w := by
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
  have est := protect q w (Harbor.g r y q) (Harbor.g r z w)
      (2*(X r z+X r R)-27+9*eps r) (by grind) (by grind) hb lo (by
    intro neg
    have vz : r*w<z := by
      by_cases t : z≤r*w
      · have := sc t
        have := congrArg (fun j => j*(w:Rat)) eq
        have := Rat.mul_pos po (show 0< -Harbor.g r z w by grind)
        unfold X at b
        grind
      omega
    have h1 := congrArg (fun j => j*(q:Rat)) eq
    have h2 := congrArg (fun j => j*(w:Rat)) eq
    rcases exterior hr hq hw hm hS hR e pair vz with res|⟨q14,w12,hi⟩
    · left;have := sc res;unfold X at *;grind
    right
    have := sc hi
    have := Rat.intCast_le_intCast.mpr w12
    have := congrArg (fun i : Int => (i:Rat)) q14
    unfold X at *;grind)
  unfold half at *
  grind

theorem outer (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (hm : 27*r-9≤2*(R+z)) (hS : R+z≤14*r-9) (hR : 1≤R)
    (e : y+z+R=27*r-9+w) (first : q*x+p*y≤2*r*p*q) (last : q*z+w*y≤2*r*q*w)
    (hx : 1≤x) (hy : 1≤y) (side : 27*r-9≤2*(y+z)) (side' : 27*r-9≤2*(x+y)) :
    0≤single 9 r x y z p q w := by
  have := edgeReduce hr hq hw hm hS hR e last side
  have := unmarked (T:=9) hr hp hq (by unfold Harbor.lit;omega) first hx hy
  unfold single;grind
end E612.Bridge
