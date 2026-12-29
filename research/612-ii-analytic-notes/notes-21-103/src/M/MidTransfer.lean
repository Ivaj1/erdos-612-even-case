import MidSlack
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}

variable {d h u : Int}

def atPart (d h u x R : Int) := (d-u)*x+u*R-h
def support (t p q w v A B : Int) : Prop :=
  0≤A ∧ 0≤B ∧ q*A≤p*(A+B+(2*q-3*t)*v) ∧ q*B≤w*(A+B+(2*q-3*t)*v)
def good (t r L x z R p q w d h k u : Int) : Prop :=
  support t p q w (d*r-k) (atPart d h u x R) (atPart d h u L z)

theorem side (s : Window t r L x y z R p q w) (hd : 0≤d)
    (l : 0≤slack t p q w d h k u) :
    q*atPart d h u x R ≤ p*(atPart d h u x R+atPart d h u L z+(2*q-3*t)*(d*r-k)) := by
  have := s.triple;have := s.left;have := s.right
  have := Int.mul_le_mul_of_nonneg_left s.first hd
  have := congrArg (fun i => d*p*i) s.triple
  have := congrArg (fun i => u*p*i) s.left
  have := congrArg (fun i => d*p*i) s.left
  have := congrArg (fun i => u*p*i) s.right
  have := congrArg (fun i => u*q*i) s.right
  unfold atPart
  unfold slack at l
  grind

theorem both (s : Window t r L x y z R p q w) (hd : 0≤d)
    (a : 0≤atPart d h u x R) (b : 0≤atPart d h (d-u) z L)
    (l : 0≤slack t p q w d h k u) (e : 0≤slack t w q p d h k (d-u)) :
    good t r L x z R p q w d h k u := by
  have := side s hd l
  have := side (flip s) hd e
  unfold good support atPart
  unfold atPart at *
  grind

theorem positive (s : Window t r L x y z R p q w) (m : p+q+w≤3*t+1)
    (a : 0≤u) (b : u≤d) (c : h≤d+u) (f : h≤2*d-u) :
    0≤atPart d h u x R := by
  have := s.hx;have := s.hR;have := s.right
  have h0 : 2≤x ∨ 2≤R := by
    by_cases g : q=w
    · have := large s m g;omega
    omega
  have := Int.mul_nonneg a (show 0≤R-1 by omega)
  have := Int.mul_nonneg (show 0≤d-u by omega) (show 0≤x-1 by omega)
  unfold atPart
  rcases h0 with i|i
  · have := Int.mul_nonneg (show 0≤d-u by omega) (show 0≤x-2 by omega)
    grind
  have := Int.mul_nonneg a (show 0≤R-2 by omega)
  grind

theorem middle (s : Window t r L x y z R p q w) (m : p+q+w≤3*t+1) :
    good t r L x z R p q w 6 9 8 3 :=
  both s (by decide)
    (positive s m (by decide) (by decide) (by decide) (by decide))
    (positive (flip s) (by omega) (by decide) (by decide) (by decide) (by decide))
    (middleSlack (enough s m))
    (middleSlack (enough (flip s) (by omega)))

theorem wings (s : Window 9 r L x y z R p q w) (m : p+q+w≤28)
    (b : u=2758 ∨ u=2796) :
    good 9 r L x z R p q w 5554 8312 7608 u :=
  both s (by decide)
    (positive s m (by omega) (by omega) (by omega) (by omega))
    (positive (flip s) (by omega) (by omega) (by omega) (by omega) (by omega))
    (sharpSlack (enough s m) b)
    (sharpSlack (enough (flip s) (by omega)) (by omega))

theorem centralThird (s : Window t r L x y z R p q w) (m : p+q+w≤3*t)
    (b : u=1 ∨ u=2) :
    good t r L x z R p q w 3 0 3 u := by
  have d := enough s (by omega)
  unfold legal at d
  have f := s.hp;have j := s.hw
  have z1 := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-w+p by omega)
  have z2 := Int.mul_nonneg (show 0≤q-w by omega) (show 0≤q-p+w by omega)
  have a := thirds f j m (by omega)
  have a' := thirds j f (t:=t) (q:=q) (by omega) (by omega)
  apply both s (by decide)
    (positive s (by omega) (by omega) (by omega) (by omega) (by omega))
    (positive (flip s) (by omega) (by omega) (by omega) (by omega) (by omega))
  all_goals rcases b with rfl|rfl <;> unfold slack at * <;> grind
end E612.Mid
