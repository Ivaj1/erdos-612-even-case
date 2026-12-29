import ShoalLoads
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem cut (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : 1≤b) (j : a*r<b*x) :
    a*(q-p-w)<b*p*(2*q-27) := by
  obtain ⟨_,f,k,_⟩:=Sea.upperClip s g
  have :=Int.mul_lt_mul_of_pos_left j f
  have :=Int.mul_le_mul_of_nonneg_left k (by omega : 0≤b)
  have :=Int.mul_pos (Int.mul_pos i s.hp) (by have :=(lowTotal s (by omega)).1;omega : 0<q-9)
  apply Int.lt_of_mul_lt_mul_right _ (by have :=s.hr;omega : 0≤r);grind

theorem middleLoad (s : Step r L x y z R p q w) (j : 3*r<x)
    (g : p+q+w≤26) : 9*r*(27-p-q-w)≤4*coreVal r x z q w := by
  have f:=(lowTotal s (by omega)).1;have h:=s.hw;have hp:=s.hp;have hr:=s.hr
  have k:=cut s g (by decide : (1:Int)≤1) (by omega : 3*r<1*x)
  have i:=rhs0 s f
  have d : 4≤p := by
    have :=(Sea.capR s g).2
    by_cases v : p≤3
    · have :=Int.mul_le_mul_of_nonneg_right v (by omega : 0≤r);omega
    omega
  by_cases a : q=14
  · subst q
    have :=primary s
    have :=Int.mul_nonneg (by omega : 0≤2-(27-p-14-w)) (by omega : 0≤r);grind
  by_cases a : q=15
  · subst q
    have :=Int.mul_nonneg (by omega : 0≤4*(15-w)-9*(27-p-15-w)) (by omega : 0≤r);grind
  by_cases a : q=16
  · subst q
    have :=Int.mul_nonneg (by omega : 0≤4*(25-3*w)-9*(27-p-16-w)) (by omega : 0≤r);grind
  by_cases a : q=17
  · subst q
    have :=Int.mul_nonneg (by omega : 0≤4*(35-5*w)-9*(27-p-17-w)) (by omega : 0≤r);grind
  have :=Int.mul_nonneg (by omega : 0≤2*q-36) (show 0≤x+(2-w)*r by
    have :=Int.mul_nonneg (by omega : 0≤5-w) (by omega : 0≤r);grind)
  have :=Int.mul_nonneg (by omega : 0≤4*(45-7*w)-9*(27-p-q-w)) (by omega : 0≤r)
  grind

theorem upperLoad (s : Step r L x y z R p q w) (j : 11*r<2*x)
    (g : p+q+w≤26) : 13*r*(27-p-q-w)≤2*coreVal r x z q w := by
  have f:=(lowTotal s (by omega)).1;have h:=s.hw;have hp:=s.hp;have hr:=s.hr
  have k:=cut s g (by decide : (1:Int)≤2) j
  have i:=rhs0 s f
  have d : 6≤p := by
    have :=(Sea.capR s g).2
    by_cases v : p≤5
    · have :=Int.mul_le_mul_of_nonneg_right v (by omega : 0≤r);omega
    omega
  by_cases a : q=14
  · subst q;omega
  by_cases a : q=15
  · subst q
    have :=Int.mul_nonneg (by omega : 0≤45-2*w-13*(27-p-15-w)) (by omega : 0≤r);grind
  have :=Int.mul_nonneg (by omega : 0≤2*q-32) (show 0≤x+(2-w)*r by
    have :=Int.mul_nonneg (by omega : 0≤4-w) (by omega : 0≤r);grind)
  have :=Int.mul_nonneg (by omega : 0≤75-6*w-13*(27-p-q-w)) (by omega : 0≤r)
  grind
end E612.Shoal
