import ShoalHeavy
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def bandCost (r x : Int) : Int := if x≤r then 0 else if x≤3*r then 2 else
  if 2*x≤11*r then 9 else if 2*x≤15*r then 26 else
  if x≤9*r then 84 else if 4*x≤45*r then 164 else 224

theorem bandPos (r x : Int) : 0≤bandCost r x := by unfold bandCost;(repeat' split) <;> omega

theorem skip (s : Step r L x y z R p q w) (g : q≤13) (j : q<w) (o : L≤x) :
    0≤4*coreVal r x z q w + r*bandCost r x*(p+q+w-27) := by
  have v:=s.hr;have b:=s.hx;have i:=s.hz
  have :=s.start.2.1;have :=s.hL
  have k:=Hill.low s
  have u : 28≤p+q+w := by
    by_cases c : 27<p+q+w
    · omega
    have :=(lowTotal s (by omega)).1;omega
  have t:=Int.mul_nonneg (by omega : 0≤w-q) (by omega : 0≤z)
  have :=Int.mul_nonneg (by omega : 0≤r) (by omega : 0≤p+q+w-27)
  unfold coreVal
  by_cases d : 27≤w+2*q
  · have :=Int.mul_nonneg (by omega : 0≤w+2*q-27) (by omega : 0≤x+2*r)
    have :=Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤r) (bandPos r x)) (by omega : 0≤p+q+w-27);grind
  have :=cliff s o
  have e : 19≤p+q+w-27 := by
    rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> omega
  have h : 26≤bandCost r x := by
    have :=s.hp
    rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> unfold bandCost <;> (repeat' split) <;> omega
  have :=Int.mul_nonneg (by omega : 0≤w+2*q-27+5) (by omega : 0≤x+2*r)
  have :=Int.mul_nonneg (by omega : 0≤r) (by omega : 0≤bandCost r x-26)
  have :=Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤r) (bandPos r x)) (by omega : 0≤p+q+w-27-19)
  grind

theorem suffice (s : Step r L x y z R p q w) (f : 10≤q) (g : q≤13)
    (b : 4*x≤a*r)
    (l : 0≤(2*q-27)*(a+8)+4*(29-2*q)*w+bandCost r x*(p+q+w-27)) :
    0≤4*coreVal r x z q w + r*bandCost r x*(p+q+w-27) := by
  have :=Int.mul_nonneg (by omega : 0≤27-2*q) (by omega : 0≤a*r-4*x)
  have :=Int.mul_nonneg (by have :=s.hw;omega : 0≤w) (by omega : 0≤q-9)
  have :=Int.mul_nonneg (by have :=s.hr;omega : 0≤r) l
  have :=rhs s
  grind

theorem interior (s : Step r L x y z R p q w) (f : 10≤q) (g : q≤13)
    (k : 2*x≤15*r) (j : w≤q) :
    0≤4*coreVal r x z q w + r*bandCost r x*(p+q+w-27) := by
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr
  have :=Hill.low s
  have cases : q=10 ∨ q=11 ∨ q=12 ∨ q=13 := by omega
  by_cases t : x≤r
  · have :=Lake.line s f g j (by decide : (1:Int)≤1) (by omega : 1*x≤1*r)
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  by_cases u : x≤3*r
  · have :=Lake.line s f g j (by decide : (1:Int)≤1) (by omega : 1*x≤3*r)
    apply suffice s f g (by omega : 4*x≤12*r)
    have b : bandCost r x=2 := by unfold bandCost;(repeat' split) <;> omega
    rw [b];rcases cases with rfl|rfl|rfl|rfl <;> omega
  by_cases v : 2*x≤11*r
  · have :=Lake.line s f g j (by decide : (1:Int)≤2) v
    apply suffice s f g (by omega : 4*x≤22*r)
    have b : bandCost r x=9 := by unfold bandCost;(repeat' split) <;> omega
    rw [b];rcases cases with rfl|rfl|rfl|rfl <;> first | omega | by_cases a : w=1 <;> omega
  have :=Lake.line s f g j (by decide : (1:Int)≤2) k
  apply suffice s f g (by omega : 4*x≤30*r)
  have b : bandCost r x=26 := by unfold bandCost;(repeat' split) <;> omega
  rw [b];rcases cases with rfl|rfl|rfl|rfl <;> first | omega | by_cases a : w=1 <;> omega
end E612.Shoal
