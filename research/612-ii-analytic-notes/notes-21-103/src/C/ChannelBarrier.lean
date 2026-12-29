import ChannelSeries
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

variable {C D X Y h k : Int}

theorem redGap (s : Window 9 r L x y z R p q w) (h : p+q+w<27) :
    4*(x-L)≤27*r := by
  have := s.hr;have := s.hL;have :=s.left
  have := widths s (by omega)
  have := (cap (flip s) (by omega)).1
  rcases splitLoss s h with g | g | ⟨rfl,rfl,rfl,g⟩ <;> omega

theorem drift (s : Window 9 r L x y z R p q w) :
    0≤5*((x-L)-(R-z))+6*(p+q+w-27) := by
  have := slope s;have := s.hp;have :=s.hw;have :=s.right;have :=s.left
  omega

def Hot (p q w : Int) := 1≤p+q+w-27 ∧ w≤q ∧ p+q+w-27+w≤27-2*q+1

theorem highGap (s : Window 9 r L x y z R p q w) (h : Hot p q w)
    (o : ¬odd 9 p q w) : 27*r≤4*(R-z) := by
  have hp :=s.hp; have hw:=s.hw; have hq:=s.hq;have hr:=s.hr
  have l:=slope s
  have h1 : p+q+w-27≤1 → 12≤q := by
    intro k;have := enough s (by omega);unfold Mid.legal at this;omega
  unfold Hot at h;unfold odd at o
  have d : (p-w)*((27-2*q)*r+q-9)≤(p+w-q)*(x-z) := by
    have := Int.mul_le_mul_of_nonneg_left s.first (show 0≤2*w by omega)
    have := Int.mul_le_mul_of_nonneg_left s.last (show 0≤2*p by omega)
    have := Int.mul_le_mul_of_nonneg_left s.first (show 0≤q-2*w by omega)
    have := Int.mul_le_mul_of_nonneg_left s.last (show 0≤2*p-q by omega)
    have := congrArg (fun u => q*(p-w)*u) s.triple
    apply Int.le_of_mul_le_mul_left _ s.hq;grind
  have := s.right
  apply Int.le_of_mul_le_mul_left (a:=p+w-q) _ (by omega)
  rw [show R=x-(q-w) by omega]
  have j : 9≤q ∧ q≤12 ∧ 1≤w ∧ w≤4 ∧ 13≤p ∧ p≤26 := by omega
  have a : 27*(p+w-q)≤4*(p-w)*(27-2*q) := by
    rcases (show q=9 ∨ q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl|rfl <;> omega
  have := Int.mul_le_mul_of_nonneg_right a (show 0≤r-16 by omega)
  have b : 27*(p+w-q)*16+4*(p+w-q)*(q-w)≤4*(p-w)*((27-2*q)*16+q-9) := by
    rcases (show q=9 ∨ q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 by omega) with rfl|rfl|rfl|rfl <;> omega
  grind

theorem fair (s : Window 9 r L x y z R p q w) (h : 28≤p+q+w)
    (l : ¬ Hot p q w) (g : ¬ Hot w q p) : Faces 12 (q-w) (p-q) (p+q+w-27) := by
  have hp :=s.hp; have hw:=s.hw; have hq:=s.hq;have hr:=s.hr
  have := slope s
  unfold Hot at l g;unfold Faces;omega
end E612.Channel
