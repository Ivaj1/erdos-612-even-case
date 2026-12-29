import BridgeCycle
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g : Nat → Rat}


theorem exterior (hr : 16≤r) (hq : 1≤q) (hw : 1≤w)
    (hm : 27*r-9≤2*(R+z)) (hS : R+z≤14*r-9) (hR : 1≤R)
    (e : y+z+R=27*r-9+w) (pair : q*z+w*y≤2*r*q*w) (bad : r*w<z) :
    (q*r-y)+2*(z-r*w)≥2*(R+z)-(27*r-9) ∨
    (q=14 ∧ 12≤w ∧ 2*(2*(R+z)-(27*r-9))≤5*(q*r-y)) := by
  have h1 : w≤13 := by
    by_cases t : 14≤w
    · have := Int.mul_le_mul_of_nonneg_left t (show 0≤r by omega)
      omega
    omega
  have u : q≤w*(q*r-y) := by
    have := Int.mul_le_mul_of_nonneg_left (show 1≤z-r*w by omega) (show 0≤q by omega)
    grind
  have v : 1≤q*r-y := by
    by_cases t : q*r-y≤0
    · have := Int.mul_le_mul_of_nonneg_left t (show 0≤w by omega);omega
    omega
  have l : 14≤q := by
    by_cases t : q≤13
    · have := Int.mul_le_mul_of_nonneg_right t (show 0≤r by omega)
      omega
    omega
  by_cases qq : q=14
  · have v2 : 2≤q*r-y := by
      by_cases t : q*r-y≤1
      · have := Int.mul_le_mul_of_nonneg_left t (show 0≤w by omega);omega
      omega
    rw [qq] at *
    omega
  have := Int.mul_le_mul_of_nonneg_right (show 15≤q by omega) (show 0≤r by omega)
  omega

theorem protect (Q W H B L : Rat) (qq : 0≤Q) (w : 0≤W) (hb : 0≤B+H)
    (n : 0≤L) (k : B<0 →
       Q*H-2*W*B≥L ∨ (Q=14 ∧ 12≤W ∧ 2*L≤5*Q*H)) :
    0≤Q*H*H+2*W*B*B+L*B := by
  have := nn qq (sq H)
  have := nn w (sq B)
  by_cases b : B<0
  · rcases k b with v|⟨e,f,j⟩
    · have := nn (show 0≤ -B by grind) (show 0≤Q*H-2*W*B-L by grind)
      have := nn (show 0≤Q*H by
        have := nn qq (show 0≤H by grind);grind) hb
      have := nn w (sq B)
      grind
    have := nn (show 0≤ -B by grind) (show 0≤5*Q*H-2*L by grind)
    have := nn (show 0≤W-12 by grind) (sq B)
    subst Q
    have := sq (4*H+5*B)
    have := sq B
    grind
  have := nn n (show 0≤B by grind)
  grind

end E612.Bridge
