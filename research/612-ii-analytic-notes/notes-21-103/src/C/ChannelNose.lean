import ChannelCoin
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

theorem splitLoss (s : Window 9 r L x y z R p q w) (h : p+q+w<27) :
    x-2*L≤6*r-2 ∨ 7*x-9*L≤44*r ∨ (p=9 ∧ q=16 ∧ w=1 ∧ 7*x-9*L≤45*r) := by
  have hr:=s.hr;have hl:=s.hL;have hx:=s.hx;have hp:=s.hp;have hw:=s.hw
  have l:=enough s (by omega);unfold Mid.legal at l
  obtain ⟨a,b,u,v⟩ := cap s (by omega)
  have h0 : 0≤(2*q-27)*r+9-q := by
    have := Int.mul_nonneg (show 0≤2*q-27-1 by omega) (show 0≤r by omega);grind
  have h1 : (2*q-26)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤x by omega);grind
  by_cases e : p=25-q
  · have : w=1 := by omega
    rw [e] at b h1
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have f : q*x≤(24-q)*(x+L+(2*q-27)*r+8) := by
    have := Int.mul_nonneg (show 0≤24-q-p by omega) (show 0≤x+L+(2*q-27)*r+8 by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤p-1 by omega)
    grind
  have g := Int.mul_le_mul_of_nonneg_right (show p≤24-q by omega) h0
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem slope (s : Window 9 r L x y z R p q w) :
    7≤q ∧ (q=7 → 99≤p+w) ∧ (q=8 → 38≤p+w) ∧ (q=9 → 26≤p+w) ∧ (q=10 → 21≤p+w) := by
  have a := s.triple; have b := s.left; have e := s.start;unfold Mid.mark at e
  have := s.hr; have := s.hx;have := s.hp; have := s.hq
  have := s.first; have := s.last
  have j := Int.mul_pos s.hq s.hx
  have f : 0<2*r*q-y := by
    by_cases k : 2*r*q≤y
    · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      grind
    omega
  have i : 7≤q := by
    by_cases k : q≤6
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*r by omega); omega
    omega
  have lim {l : Int} (h : p+w≤l) : q*(x+z)≤l*(2*r*q-y) := by
    have := Int.mul_le_mul_of_nonneg_right h (show 0≤2*r*q-y by omega)
    grind
  refine ⟨i,?_,?_,?_,?_⟩ <;> intro h <;> subst q
  · by_cases k : p+w≤98
    · have := lim k;omega
    omega
  · by_cases k : p+w≤37
    · have := lim k;omega
    omega
  · by_cases k : p+w≤25
    · have := lim k;omega
    omega
  · by_cases k : p+w≤20
    · have := lim k;omega
    omega

theorem unit (s : Window 9 r L x y z R p q w) (e : m=p+q+w-27) :
    0≤(x-2*L)-(R-2*z)+3*m ∧ 8≤14*(x-R)+18*(z-L)+23*m ∧
    (m≤1 → 5≤(x-2*L)-(R-2*z) ∧ 100≤14*(x-R)+18*(z-L)) ∧
    (m<0 → 19≤(x-2*L)-(R-2*z) ∧ 236≤14*(x-R)+18*(z-L)) := by
  have l := slope s;have hp:=s.hp;have hw:=s.hw;have :=s.right;have :=s.left
  have f : m≤1 → 12≤q ∧ (m≤0 → 14≤q) := by
    intro b
    have := enough s (by omega);unfold Mid.legal at this;omega
  omega
end E612.Channel
