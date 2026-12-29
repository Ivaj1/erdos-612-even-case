import ShoalLarge
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem coreHigh (s : Step r L x y z R p q w) (g : z≤R) (e : 14≤q) :
    0≤coreVal r x z q w := by
  by_cases c : q≤w
  · have :=Int.mul_nonneg (by omega : 0≤w+2*q-27) (by have :=s.hx;have :=s.hr;omega : 0≤x+2*r)
    have :=Int.mul_nonneg (by omega : 0≤w-q) (by have :=s.hz;omega : 0≤z)
    unfold coreVal;grind
  have :=high s g e
  have :=Int.mul_nonneg (by omega : 0≤q-w) (by have :=s.hx;have :=s.hr;omega : 0≤x+3*r)
  unfold coreVal margin at *;grind

theorem inner (s : Step r L x y z R p q w) (g : z≤R) (e : L≤x) (k : 2*x≤15*r) :
    0≤4*coreVal r x z q w+r*bandCost r x*(p+q+w-27) := by
  have h:=s.hr
  by_cases i : q≤13
  · by_cases j : w≤q
    · by_cases c : q≤9
      · exact False.elim (Quay.die s k c j)
      exact interior s (by omega) i k j
    exact skip s i (by omega) e
  have v:=coreHigh s g (by omega)
  by_cases b : 27≤p+q+w
  · have :=Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤r) (bandPos r x)) (by omega : 0≤p+q+w-27);omega
  unfold bandCost
  split
  · grind
  split
  · have :=halfLoad s g (by omega) (by omega) (by omega);grind
  split
  · have :=middleLoad s (by omega) (by omega);grind
  have :=upperLoad s (by omega) (by omega);grind

theorem outerBound (s : Step r L x y z R p q w) (g : z≤R) (e : L≤x) (k : 15*r<2*x) :
    0≤4*margin r x z q w+13*r*bandCost r x*(p+q+w-27) := by
  have h:=s.hr
  by_cases i : q≤13
  · by_cases j : w≤q
    · exact exterior s i k j
    have :=skip s i (by omega) e
    have :=Int.mul_nonneg (by omega : 0≤w-q) (by have :=s.hx;omega : 0≤x+3*r)
    unfold coreVal margin at *;grind
  have v:=high s g (by omega)
  have f : 27≤p+q+w := by
    by_cases c : p+q+w≤26
    · have :=(Bank.size s c).2.2.1;omega
    omega
  have :=Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤13*r) (bandPos r x)) (by omega : 0≤p+q+w-27)
  omega

def potential (r x L : Int) :=
  104*(x+2*r)*L+max 0 ((2*x+6*r)*(2*x+6*r)-441*r*r)
def tax (r x : Int) := 104*(x+2*r)+26*r*bandCost r x

theorem terrain (s : Step r L x y z R p q w) (g : z≤R) (e : L≤x) :
    potential r x L≤potential r R z+tax r x*(p+q+w-27) := by
  have t:=s.hr;have h:=s.hx
  have f : R=x-(q-w) := by have :=s.right;omega
  have i : L=z-(q-p) := by have :=s.left;omega
  by_cases k : 2*x≤15*r
  · have b:=inner s g e k
    have :=Int.mul_nonneg (by omega : 0≤15*r-2*x) (by omega : 0≤27*r+2*x)
    have b0 : potential r x L=104*(x+2*r)*L := by
      unfold potential;rw [Int.max_eq_left (by grind : (2*x+6*r)*(2*x+6*r)-441*r*r≤0)];omega
    have b1 : 104*(R+2*r)*z≤potential r R z := by unfold potential;omega
    rw [b0]
    apply Int.le_trans _ (Int.add_le_add_right b1 _)
    rw [i,f];unfold tax;unfold coreVal at b;grind
  have b:=outerBound s g e (by omega)
  have :=Int.mul_nonneg (by omega : 0≤2*x-15*r) (by omega : 0≤27*r+2*x)
  have b0 : potential r x L=4*quad r x L-441*r*r := by
    unfold potential quad;rw [Int.max_eq_right (by grind : 0≤(2*x+6*r)*(2*x+6*r)-441*r*r)];grind
  have b1 : 4*quad r R z-441*r*r≤potential r R z := by
    have :=show (2*R+6*r)*(2*R+6*r)-441*r*r≤max 0 ((2*R+6*r)*(2*R+6*r)-441*r*r) by omega
    unfold quad potential;grind
  have :=identity s
  have :=sqr (q-w)
  unfold tax;grind
end E612.Shoal
