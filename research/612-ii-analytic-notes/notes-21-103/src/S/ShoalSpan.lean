import ShoalSpeed
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem widthAux (s : Step r L x y z R p q w) (g : p+q+w≤26)
    (l : 1≤b) (j : a≤9*b) (i : b*((p+w)*(2*q-27))≤a*(q-p-w)) :
    b*(x+L+27-p-q-w+2)≤a*(r-1) := by
  obtain ⟨_,pos,_,_,t⟩:=upperClip s g
  have t0 : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    simpa using t 1 1 (p+w) (q-p-w) (by omega) (by omega) (by omega) (by omega)
  have :=s.hw;have :=s.hp;have :=s.hr;have :=s.left;have :=(lowTotal s (by omega)).1
  by_cases m : q≤18
  · have :=Int.mul_nonneg (by omega : 0≤18-q) (by omega : 0≤p+w)
    have h : (q-p-w)*(x+z)≤(p+w)*(2*q-27)*(r-1) := by grind
    have :=Int.mul_le_mul_of_nonneg_left h (by omega : 0≤b)
    have :=Int.mul_le_mul_of_nonneg_right i (by omega : 0≤r-1)
    have k : b*(x+z)≤a*(r-1) := by
      apply Int.le_of_mul_le_mul_left _ pos;grind
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) k
  have :=Int.mul_nonneg (by omega : 0≤q-9) (by omega : 0≤p+w)
  have h : (q-p-w)*(x+z)≤(p+w)*(2*q-27)*r := by grind
  have :=Int.mul_le_mul_of_nonneg_left h (by omega : 0≤b)
  have :=Int.mul_le_mul_of_nonneg_right i (by omega : 0≤r)
  have k : b*(x+z)≤a*r := by
    apply Int.le_of_mul_le_mul_left _ pos;grind
  have :=Int.mul_nonneg (by omega : 0≤z-L-(27-p-q-w)-2-9) (by omega : 0≤b);grind

theorem narrow (s : Step r L x y z R p q w) (g : p+q+w≤26)
    (f : limit n a b) (i : 2*q-p-w<n*(27-p-q-w)) :
    b*(x+L+27-p-q-w+2)≤a*(r-1) := by
  obtain ⟨_,l,_,j,t⟩:=f
  apply widthAux s g l j
  have h:=t q (27-p-q-w) (lowTotal s (by omega)).1 (by omega) (by omega)
  unfold big small at h;grind

theorem allWidths (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    3*(x+L+27-p-q-w+2)≤25*(r-1) := by
  have :=(lowTotal s (by omega)).1;have :=s.hp;have :=s.hw
  exact narrow s g (anyRate 48 (by decide)) (by omega)
end E612.Shoal
