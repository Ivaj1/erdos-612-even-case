import BankRoad
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

theorem horizontal (s : Step r L x y z R p q w) (a : L≤x) :
    29≤p+2*q := by
  have d := a
  have h := (low s).1
  have hp:=s.hp;have hx:=s.hx;have hl:=s.hL;have hr:=s.hr
  have c := s.start
  unfold sector at c
  have h1 : q*(x+L)≤2*p*(x+L+(2*q-27)*r+9-p) := by
    have := Int.mul_le_mul_of_nonneg_left d (show 0≤q by omega)
    have := congrArg (fun n => p*n) s.triple
    have := congrArg (fun n => p*n) s.left
    have := s.first;grind
  have v : 0≤x+L+(2*q-27)*r+9-p := by
    by_cases hv : x+L+(2*q-27)*r+9-p<0
    · have := Int.mul_pos (show 0<2*p by omega) (show 0< -(x+L+(2*q-27)*r+9-p) by omega)
      have := Int.mul_pos (show 0<q by omega) (show 0<x+L by omega);grind
    omega
  have lo : ∀ b, p≤b → q*(x+L)≤2*b*(x+L+(2*q-27)*r+9) := by
    intro b e
    have := Int.mul_nonneg (show 0≤b-p by omega) v
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤p by omega)
    grind
  by_cases f : 29≤p+2*q
  · exact f
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := lo 14 (by omega);omega
  · have := lo 12 (by omega);omega
  · have := lo 10 (by omega);omega
  · have := lo 8 (by omega);omega
  · have := lo 6 (by omega);omega
  · have := lo 4 (by omega);omega
  have := lo 2 (by omega);omega

theorem cliff (s : Step r L x y z R p q w) (a : L≤x) :
    (27-2*q)*r+p-9<2*x := by
  have := s.first;have := s.triple;have := s.left;have := s.hp
  have := Int.mul_pos s.hq s.hx
  have := congrArg (fun v => p*v) s.left
  have := congrArg (fun v => p*v) s.triple
  by_cases d : 2*x≤(27-2*q)*r+p-9
  · have := Int.mul_nonneg (show 0≤p by omega)
      (show 0≤(27-2*q)*r+p-9-(x+L) by omega)
    grind
  omega

theorem flat (s : Step r L x y z R p q w) (g : w≤q) :
    p*((27-2*q)*r+q-9)≤(p+w-q)*x := by
  have := Int.mul_le_mul_of_nonneg_left s.first (show 0≤q-w by omega)
  have := Int.mul_le_mul_of_nonneg_left s.last (show 0≤p by have := s.hp;omega)
  have := congrArg (fun v => p*q*v) s.triple
  apply Int.le_of_mul_le_mul_left _ s.hq
  grind

theorem line (s : Step r L x y z R p q w) (l : 10≤q) (u : q≤13)
    (g : w≤q) (hc : 1≤c) (atX : c*x≤d*r) :
    c*p*(27-2*q)<d*(p+w-q) := by
  have := low s;have := s.hr
  have := Int.mul_le_mul_of_nonneg_left (flat s g) (show 0≤c by omega)
  have := Int.mul_le_mul_of_nonneg_left atX (show 0≤p+w-q by omega)
  have := Int.mul_pos (Int.mul_pos hc s.hp) (show 0<q-9 by omega)
  apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
  grind
end E612.Lake
