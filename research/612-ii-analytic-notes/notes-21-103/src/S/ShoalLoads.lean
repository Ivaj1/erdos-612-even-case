import ShoalProduct
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def coreVal (r x z q w : Int) := (w+2*q-27)*(x+2*r)-(q-w)*z

theorem rhs (s : Step r L x y z R p q w) :
    (2*q-27)*(x+2*r)+(29-2*q)*w*r+(q-9)*w≤coreVal r x z q w := by
  have :=s.last
  have :=congrArg (fun t => w*t) s.triple
  unfold coreVal;grind

theorem rhs0 (s : Step r L x y z R p q w) (h : 14≤q) :
    (2*q-27)*(x+(2-w)*r)+2*w*r≤coreVal r x z q w := by
  have :=rhs s
  have :=Int.mul_nonneg (by omega : 0≤q-9) (by have :=s.hw;omega : 0≤w)
  grind

theorem primary (s : Step r L x y z R p 14 w) : x+3*r≤coreVal r x z 14 w := by
  have :=Int.mul_nonneg (by have :=s.hw;omega : 0≤w-1) (by have :=s.hr;omega : 0≤r)
  have :=rhs0 s (by omega);grind

theorem halfLoad (s : Step r L x y z R p q w) (o : z≤R) (j : r<x) (k : x≤3*r)
    (g : p+q+w≤26) : r*(27-p-q-w)≤2*coreVal r x z q w := by
  have f:=(lowTotal s (by omega)).1;have h:=s.hw;have hx:=s.hx;have hp:=s.hp;have hr:=s.hr;have t:=s.right
  by_cases u : q=14
  · subst q
    have :=(Sea.upperClip s g).2.2.1
    have :=Int.mul_lt_mul_of_pos_left j (by omega : 0<14-p-w)
    have c : 14-p-w<p := by
      by_cases d : p≤14-p-w
      · have :=Int.mul_le_mul_of_nonneg_right d (by omega : 0≤r);grind
      omega
    have :=Int.mul_le_mul_of_nonneg_left (by omega : 27-p-14-w≤5) (by omega : 0≤r)
    have :=primary s;omega
  have q1 : 15≤q := by omega
  have k1 : 5*r≤coreVal r x z q w := by
    have le:=rhs0 s f
    by_cases v : w≤3 ∨ (w≤4 ∧ 2*r≤x)
    · have a : 0≤x+(2-w)*r := by
        rcases v with v|v
        · have :=Int.mul_le_mul_of_nonneg_right v (by omega : 0≤r);grind
        have :=Int.mul_le_mul_of_nonneg_right v.1 (by omega : 0≤r);grind
      have :=Int.mul_nonneg (by omega : 0≤2*q-30) a
      rcases v with v|v
      · have :=Int.mul_le_mul_of_nonneg_right v (by omega : 0≤r);grind
      have :=Int.mul_le_mul_of_nonneg_right v.1 (by omega : 0≤r);grind
    have u:=Int.mul_nonneg (by omega : 0≤q-w) (by omega : 0≤x-z)
    have y:=Int.mul_nonneg (by omega : 0≤q-15) (by omega : 0≤x+4*r)
    unfold coreVal
    by_cases c : 2*r≤x
    · have :=Int.mul_nonneg (by omega : 0≤w-5) (by omega : 0≤2*x+2*r);grind
    have :=Int.mul_nonneg (by omega : 0≤w-4) (by omega : 0≤2*x+2*r);grind
  have :=Int.mul_le_mul_of_nonneg_left (by omega : 27-p-q-w≤10) (by omega : 0≤r)
  omega
end E612.Shoal
