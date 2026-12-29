import ShoalSums
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def quad (r x L : Int) := 26*(x+2*r)*L+(x+3*r)*(x+3*r)
def margin (r x z q w : Int) := 13*((w+2*q-27)*(x+2*r)-(q-w)*z)-(q-w)*(x+3*r)

theorem identity (s : Step r L x y z R p q w) :
    quad r R z-quad r x L+26*(x+2*r)*(p+q+w-27)=
      2*margin r x z q w+(q-w)*(q-w) := by
  have t : R=x-(q-w) := by have :=s.right;omega
  have u : L=z-(q-p) := by have :=s.left;omega
  rw [t,u];unfold quad margin;grind

def a0 (q w : Int) := 25*q-351+w
def b0 (q w : Int) := 49*q-702+(380-26*q)*w
def c0 (q w : Int) := 27*w+12*q-351
def d0 (q w : Int) := 29*w+49*q-702

theorem sqr (x : Int) : 0≤x*x := by
  by_cases f : 0≤x
  · exact Int.mul_nonneg f f
  have :=Int.mul_nonneg (by omega : 0≤ -x) (by omega : 0≤ -x)
  grind

theorem determinant (q w : Int) (g : 15≤q) (f : 1≤w) :
    0<a0 q w*d0 q w-b0 q w*c0 q w := by
  have l : 0≤24*w+49 := by omega
  have k : 0≤54*w*w-375*w+768 := by
    have :=sqr (36*w-125);grind
  have u : 0<23*w*w-144*w+495 := by
    have :=sqr (23*w-72);grind
  have :=Int.mul_nonneg l (sqr (q-15))
  have :=Int.mul_nonneg k (by omega : 0≤q-15)
  unfold a0 b0 c0 d0;grind

theorem straight (s : Step r L x y z R p q w) :
    a0 q w*x+b0 q w*r+13*(q-9)*w≤margin r x z q w := by
  have :=s.last
  have :=congrArg (fun t => w*t) s.triple
  unfold a0 b0 margin;grind

theorem across (s : Step r L x y z R p q w) (g : z≤R) :
    c0 q w*x+d0 q w*r≤margin r x z q w ∨ q≤w := by
  have t:=s.right
  by_cases f : q≤w
  · exact Or.inr f
  have :=Int.mul_nonneg (by omega : 0≤q-w) (by omega : 0≤x-z)
  left;unfold c0 d0 margin;grind

theorem high (s : Step r L x y z R p q w) (g : z≤R) (f : 14≤q) :
    0≤margin r x z q w := by
  have l:=s.hr;have b:=s.hw;have x1:=s.hx
  have u:=straight s
  have l0 : a0 q w*x+b0 q w*r≤margin r x z q w := by
    have :=Int.mul_nonneg (by omega : 0≤q-9) (by omega : 0≤w);grind
  by_cases i : q=14
  · subst q
    have :=Int.mul_nonneg (by omega : 0≤w-1) (by omega : 0≤x+16*r)
    unfold a0 b0 at l0;grind
  have na : 0<a0 q w:=by unfold a0;omega
  have nd : 0<d0 q w:=by unfold d0;omega
  rcases across s g with m|m
  · by_cases j : 0≤c0 q w
    · have :=Int.mul_nonneg j (by omega : 0≤x)
      have :=Int.mul_pos nd (by omega : 0<r);omega
    by_cases v : 0≤margin r x z q w
    · exact v
    have k:=Int.mul_neg_of_pos_of_neg na (show c0 q w*x+d0 q w*r<0 by omega)
    have h:=Int.mul_pos_of_neg_of_neg (show c0 q w<0 by omega)
      (show a0 q w*x+b0 q w*r<0 by omega)
    have :=Int.mul_pos (determinant q w (by omega) b) (by omega : 0<r)
    grind
  have :=Int.mul_nonneg (by omega : 0≤w+2*q-27) (by omega : 0≤x+2*r)
  have :=Int.mul_nonneg (by omega : 0≤w-q) (by have :=s.hz;omega : 0≤13*z+x+3*r)
  unfold margin;grind
end E612.Shoal
