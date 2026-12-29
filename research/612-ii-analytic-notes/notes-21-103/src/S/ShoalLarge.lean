import ShoalSmall
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem outsideRhs (s : Step r L x y z R p q w) (g : q≤13) (i : w≤q)
    (b : 4*x≤a*r)
    (l : (if q<9 then 52 else 0)≤a0 q w*a+4*b0 q w+13*bandCost r x*(p+q+w-27)) :
    0≤4*margin r x z q w + 13*r*bandCost r x*(p+q+w-27) := by
  have t:=straight s
  have :=Int.mul_nonneg (by unfold a0;omega : 0≤ -a0 q w) (by omega : 0≤a*r-4*x)
  have :=Int.mul_nonneg (by have :=s.hr;omega : 0≤r) (by split at l <;> omega : 0≤a0 q w*a+4*b0 q w+13*bandCost r x*(p+q+w-27))
  have :=s.hw
  by_cases d : 9≤q
  · have :=Int.mul_nonneg (by omega : 0≤w) (by omega : 0≤q-9);grind
  have :=(Hill.low s).1
  have j : 0≤margin r x z q w*4-4*a0 q w*x-4*b0 q w*r+832 := by
    have :=Int.mul_nonneg (by omega : 0≤2+(q-9)) (by omega : 0≤w);grind
  rw [ite_eq_left (by omega : q<9)] at l
  have :=Int.mul_nonneg (by have :=s.hr;omega : 0≤r)
      (by omega : 0≤a0 q w*a+4*b0 q w+13*bandCost r x*(p+q+w-27)-52)
  have :=s.hr;grind

theorem exterior (s : Step r L x y z R p q w) (g : q≤13)
    (k : 15*r<2*x) (j : w≤q) :
    0≤4*margin r x z q w + 13*r*bandCost r x*(p+q+w-27) := by
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr;have :=s.start.2.1;have :=s.hL
  obtain ⟨b,h7,h8,h9,h10,h11,h12,h13⟩:=Hill.low s
  by_cases f : q≤9
  · have y : 84≤bandCost r x := by unfold bandCost;(repeat' split) <;> omega
    apply outsideRhs s g j (by omega : 4*x≤54*r)
    have :=Int.mul_le_mul_of_nonneg_right (by omega : 1092≤13*bandCost r x) (show 0≤p+q+w-27 by
      rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl <;> omega)
    unfold a0 b0;split <;> rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl <;> omega
  have cases : q=10 ∨ q=11 ∨ q=12 ∨ q=13 := by omega
  by_cases u : x≤9*r
  · have :=Lake.line s (by omega) g j (by decide : (1:Int)≤1) (by omega : 1*x≤9*r)
    apply outsideRhs s g j (by omega : 4*x≤36*r)
    have b : bandCost r x=84 := by unfold bandCost;(repeat' split) <;> omega
    rw [b];unfold a0 b0;split <;> try omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      first | omega | by_cases a : w≤4 <;> omega
  by_cases v : 4*x≤45*r
  · have :=Lake.line s (by omega) g j (by decide : (1:Int)≤4) v
    apply outsideRhs s g j v
    have b : bandCost r x=164 := by unfold bandCost;(repeat' split) <;> omega
    rw [b];unfold a0 b0;split <;> try omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      first | omega | by_cases a : w=1 <;> omega
  apply outsideRhs s g j (by omega : 4*x≤54*r)
  have b : bandCost r x=224 := by unfold bandCost;(repeat' split) <;> omega
  rw [b];unfold a0 b0;split <;> try omega
  rcases cases with rfl|rfl|rfl|rfl <;> omega
end E612.Shoal
