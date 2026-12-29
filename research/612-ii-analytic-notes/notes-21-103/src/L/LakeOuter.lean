import LakeExample
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def arch (r x : Int) := min (23*r) (max 0 (4*x-22*r))
def price (r x : Int) := 13*rate r x + (if 11*r<2*x then 84 else 0)
     - (if 15*r<2*x then 84 else 0)

theorem middleLoss (s : Step r L x y z R p q w) (g : 11*r<2*x) (u : p+q+w≤26) :
    0≤130*(q-p)-20*(q-w)+370*(p+q+w-27) := by
  have a := (lowTotal s (by omega)).1
  have := s.hp;have := s.hw;have := s.hr
  have i :=s.first;have l :=s.last;have t :=s.triple
  have h : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left h (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have k : 11*(q-p-w)<2*p*(2*q-27) := by
    have := Int.mul_lt_mul_of_pos_left g (show 0<q-p-w by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-9 by omega)
    apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=1 <;> omega

theorem middleGain (s : Step r L x y z R p q w) (v : 2*x≤15*r) (u : 27≤p+q+w) :
    0≤130*(q-p)-20*(q-w)+370*(p+q+w-27) := by
  have := low s;have := s.hp;have :=s.hw
  by_cases f : 10≤q ∧ q≤13 ∧ w≤q
  · have := line s f.1 f.2.1 f.2.2 (c:=2) (d:=15) (by omega) v
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;>
      first | omega | by_cases j : w=1 <;> omega
  omega

theorem far (s : Step r L x y z R p q w) (g : 15*r<2*x) :
    0≤130*(q-p)-20*(q-w)+533*(p+q+w-27) ∨ 45*r≤4*R := by
  have :=s.hw;have :=s.hp;have :=low s;have :=s.right
  have v : 27≤p+q+w := by
    by_cases h : p+q+w≤26
    · have := (size s h).2.2.1;omega
    omega
  by_cases f : p=15 ∧ q=12 ∧ w=1
  · obtain ⟨rfl,rfl,rfl⟩:=f
    have := flat s (by omega)
    omega
  left
  by_cases k : q=12 <;> omega
end E612.Lake
