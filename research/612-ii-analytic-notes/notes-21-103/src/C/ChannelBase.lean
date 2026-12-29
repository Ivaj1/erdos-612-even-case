import MidStep
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

def span (t : Int) : Int := if t=7 then 9 else if t=8 then 11 else 12
def wall (t r : Int) := if t=7 then 11*r+15 else if t=8 then 14*r+1 else 17*r-5
def odd (t p q w : Int) : Prop := t=9 ∧ p=14 ∧ q=13 ∧ w=1

theorem range (s : Window t r L x y z R p q w) :
    (t=7 ∨ t=8 ∨ t=9) ∧ x+z≤14*r+q-1 ∧
    (t=7 → 2*(x+z)≤21*r+2*q-10) ∧ (t=8 → 2*(x+z)≤24*r+2*q-11) := by
  have := s.left;have :=s.hp;have :=s.hr
  have v := s.start
  unfold Mid.mark at v;omega

theorem clearQ (s : Window t r L x y z R p q w)
    (v : p+q+w-3*t≤3*t-2*q) : t≤q := by
  have ht := range s
  have hr := s.hr;have hx := s.hx;have hq := s.hq;have hp := s.hp
  have eq := s.triple;have a := s.first;have b := s.last
  have g : 0≤2*r*q-y := by
    by_cases f : 2*r*q<y
    · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos hq hx;grind
    omega
  by_cases u : q<t
  · have h : q*(x+z)≤(6*t-3*q)*(2*r*q-y) := by
      have := Int.mul_nonneg (show 0≤6*t-3*q-p-w by omega) g;grind
    rcases ht.1 with rfl|rfl|rfl <;>
      rcases (show q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  omega

theorem project (s : Window t r L x y z R p q w) (b : w≤q) :
    p*((3*t-2*q)*r+q-t)≤(p+w-q)*x := by
  have hp := s.hp;have hq:=s.hq;have eq:=s.triple
  have := Int.mul_le_mul_of_nonneg_left s.last (show 0≤p by omega)
  have := Int.mul_le_mul_of_nonneg_left s.first (show 0≤q-w by omega)
  have := congrArg (fun i => p*q*i) eq
  apply Int.le_of_mul_le_mul_left _ hq;grind

theorem guarded (s : Window t r L x y z R p q w) (hw : w≤q)
    (hm : 1≤p+q+w-3*t) (hot : p+q+w-3*t+w≤3*t-2*q+1) :
    (wall t r≤2*x ∧ wall t r≤2*R) ∨ odd t p q w := by
  have hp := s.hp;have w1 := s.hw;have h := s.hr;have f:=s.right
  have top := range s
  have z0 := project s hw
  have low := clearQ s (by omega)
  by_cases o : odd t p q w
  · exact Or.inr o
  left
  suffices wall t r+2*(q-w)≤2*x by omega
  apply Int.le_of_mul_le_mul_left (a:=p+w-q) _ (by omega)
  have start : 0≤p+w-q := by omega
  have wg : 0≤p-q-2*(p+q+w-3*t)+1 := by omega
  have up : 0≤3*t-2*q-(p+q+w-3*t) := by omega
  have := Int.mul_nonneg start (show 0≤w-1 by omega)
  have := Int.mul_nonneg wg (show 0≤r-16 by omega)
  have := Int.mul_nonneg up (show 0≤r-16 by omega)
  have := Int.mul_nonneg (show 0≤p+q+w-3*t-1 by omega) (show 0≤r-16 by omega)
  have := Int.mul_nonneg (show 0≤w-1 by omega) (show 0≤r-16 by omega)
  unfold wall; unfold odd at o
  rcases top.1 with rfl|rfl|rfl <;>
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 1500)

end E612.Channel
