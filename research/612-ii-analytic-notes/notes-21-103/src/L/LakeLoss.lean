import LakeRise
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

theorem losses (s : Step r L x y z R p q w) (u : p+q+w≤26) :
    0≤10*(q-p)-(q-w)+rate r x*(p+q+w-27) := by
  have a := (lowTotal s (by omega)).1
  have i :=s.first;have l :=s.last;have t :=s.triple
  have :=s.hx;have :=s.hz;have :=s.hp;have :=s.hw;have hr:=s.hr
  have el :=s.left;have er :=s.right
  have v : (2*q-27)*r+9-q≥0 := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤2*q-27 by omega) (show 0≤r by omega)
    by_cases g : q=14
    · subst q;omega
    have := Int.mul_le_mul_of_nonneg_right (show 3≤2*q-27 by omega) (show 0≤r by omega)
    grind
  have h : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left h (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have g : ∀ c d, 0≤c → c*p*(2*q-27)≤d*(q-p-w) → c*x≤d*r := by
    intro c d cp ge
    have := Int.mul_le_mul_of_nonneg_right ge (show 0≤r by omega)
    have := Int.mul_le_mul_of_nonneg_left b cp
    have := Int.mul_nonneg (Int.mul_nonneg cp (show 0≤p by omega)) (show 0≤q-9 by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q-p-w by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  have high : ∀ c d, 0≤c → d*r<c*x → d*(q-p-w)<c*p*(2*q-27) := by
    intro c d h j
    by_cases f : c*p*(2*q-27)≤d*(q-p-w)
    · have := g c d h f;omega
    omega
  have v := (size s u).2.2.1
  clear s i l t b h g
  unfold rate
  split
  · omega
  rename_i hj
  split
  · have := high 1 1 (by omega) (by omega)
    rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (by_cases jj : w=1 <;> omega)
  rename_i hj
  split
  · have := high 3 5 (by omega) (by omega)
    rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (by_cases jj : w=1 <;> omega)
  rename_i hj
  split
  · have := high 4 9 (by omega) (by omega)
    rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (by_cases jj : w=1 <;> omega)
  rename_i hj
  split
  · have := high 3 10 (by omega) (by omega)
    rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (by_cases jj : w=1 <;> omega)
  rename_i hj
  · have := high 2 11 (by omega) (by omega)
    rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (by_cases jj : w=1 <;> omega)

theorem localCost (s : Step r L x y z R p q w) (a : L≤x) :
    R-x+10*(z-L)+rate r x*(p+q+w-27)≥0 := by
  have := s.left;have := s.right
  by_cases u : p+q+w≤26
  · have := losses s u;omega
  have := gains s a (by omega);omega
end E612.Lake
