import BasinEnvelope
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def mask (r x L : Int) := max 0 (min (10*r) (min (32*(x-5*r))
    (min (15*L-x-5*r-8) (12*L+x-14*r-8))))

theorem spread (s : Step r L x y z R p q w) :
    mask r R z-mask r x L≤max 0 (max (-32*(q-w))
      (max (15*(q-p)+(q-w)) (12*(q-p)-(q-w)))) := by
  have :=s.left;have :=s.right
  unfold mask;omega

theorem single (s : Step r L x y z R p q w) (g : p+q+w≤27) (i : q≤16) (j : w=1) :
    mask r R z=0 ∧ mask r x L=0 := by
  subst w
  have a:=lowTotal s g;have :=s.left;have :=s.right;have :=s.last
  have :=s.triple;have :=s.hz;have :=s.hr
  have :=s.hL;have d:=s.start;unfold sector at d
  have b : 15*z≤R+5*r+8 := by
    rcases (show q=14 ∨ q=15 ∨ q=16 by omega) with rfl|rfl|rfl <;> omega
  unfold mask;omega

theorem mask9 (s : Step r L x y z R p q w) (e : p=9 ∧ q=15 ∧ w=2) :
    mask r R z-mask r x L≤59 := by
  obtain ⟨rfl,rfl,rfl⟩:=e
  have :=s.left;have :=s.right;have :=s.triple;have :=s.first
  have : 2*x≤9*r+3*L := by omega
  unfold mask;omega

theorem strongLoss (s : Step r L x y z R p q w) (g : p+q+w≤26) (h : 11*r<2*x) :
    (w=1 ∧ q≤16) ∨ (p=9 ∧ q=15 ∧ w=2) ∨
    15*(q-p)+(q-w)≤4*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by

  have a := (lowTotal s (by omega)).1
  have := s.hp;have := s.hw;have := s.hr
  have i :=s.first;have l :=s.last;have t :=s.triple
  have raw : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left raw (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have k : 11*(q-p-w)<2*p*(2*q-27) := by
    have := Int.mul_lt_mul_of_pos_left h (show 0<q-p-w by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-9 by omega)
    apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | omega | by_cases j : w=1 <;> first | omega | by_cases l : w=2 <;> first | omega | by_cases k3 : w=3 <;> omega

theorem maskLoss (s : Step r L x y z R p q w) (g : p+q+w≤26) (h : 11*r<2*x) :
    mask r R z-mask r x L≤4*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by
  have a:=lowTotal s (by omega);have :=middleLoss s h g
  rcases strongLoss s g h with c|c|c
  · have := single s (by omega) c.2 c.1;omega
  · have :=mask9 s c;omega
  have :=spread s;omega

theorem warmLoss (s : Step r L x y z R p q w) (g : p+q+w≤26) (h : 5*r<x) :
    (w=1 ∧ q≤16) ∨
    15*(q-p)+(q-w)≤4*(13*(q-p)+37*(p+q+w-27)) := by

  have a := (lowTotal s (by omega)).1
  have := s.hp;have := s.hw;have := s.hr
  have i :=s.first;have l :=s.last;have t :=s.triple
  have raw : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left raw (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have k : 5*(q-p-w)<p*(2*q-27) := by
    have := Int.mul_lt_mul_of_pos_left h (show 0<q-p-w by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-9 by omega)
    apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | omega | by_cases j : w=1 <;> first | omega | by_cases l : w=2 <;> first | omega | by_cases k3 : w=3 <;> omega

theorem warmMask (s : Step r L x y z R p q w) (g : p+q+w≤26) (h : 5*r<x) :
    mask r R z-mask r x L≤4*(13*(q-p)+37*(p+q+w-27)) := by
  have a:=lowTotal s (by omega);have :=medium s (by have :=s.hr;omega) g
  rcases warmLoss s g h with c|c
  · have := single s (by omega) c.2 c.1;omega
  have :=spread s;omega
end E612.Basin
