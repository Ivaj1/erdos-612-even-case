import SeaGain
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem strongRight (s : Step r L x y z R p q w) (a : r≤z) (u : p+q+w≤26) :
    q-p-w < (2*q-27)*w := by
  have :=s.hw;have :=s.hr;have := (lowTotal s (by omega)).1
  have :=Tide.clip (flip s) (by omega)
  have :=Int.mul_nonneg (by omega : 0≤q-p-w) (by omega : 0≤z-r)
  have :=Int.mul_pos s.hw (by omega : 0<q-9)
  apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤r);grind

theorem losses (s : Step r L x y z R p q w) (a : r≤z) (u : p+q+w≤26) :
    0≤8*(q-p)-2*(q-w)+charge r x*(p+q+w-27) := by
  have h0 :=strongRight s a u
  have t := (lowTotal s (by omega)).1
  have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have right : ∀ c d, 0<c → d*r<c*x → d*(q-p-w)<c*p*(2*q-27) := by
    intro c d h e
    have :=Tide.clip s u
    have :=Int.mul_lt_mul_of_pos_right e (by omega : 0<q-p-w)
    have :=Int.mul_le_mul_of_nonneg_left (Tide.clip s u) (by omega : 0≤c)
    have :=Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h) (Int.le_of_lt hp)) (by omega : 0≤q-9)
    apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤r);grind
  have cap : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  clear s
  unfold charge
  split
  · rcases cap with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | by_cases h2 : w≤2 <;> first | omega | by_cases h3 : w=3 <;> omega
  rename_i h
  have m:=right 7 15 (by omega) (by omega)
  split
  · rcases cap with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | by_cases h2 : w≤2 <;> first | omega | by_cases h3 : w=3 <;> omega
  have n:=right 2 13 (by omega) (by omega)
  rcases cap with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | by_cases h2 : w≤2 <;> first | omega | by_cases h3 : w=3 <;> omega

theorem localCost (s : Step r L x y z R p q w) (a : L≤x) (z0 : r≤z) (x0 : 2*x≤15*r) :
    0≤8*(z-L)-2*(x-R)+charge r x*(p+q+w-27) := by
  have :=s.left;have :=s.right
  by_cases u : p+q+w≤26
  · have :=losses s z0 u;omega
  have :=wins s a z0 x0 (by omega);omega
end E612.Sea
