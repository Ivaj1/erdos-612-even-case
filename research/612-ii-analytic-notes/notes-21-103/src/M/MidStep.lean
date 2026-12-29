import Std
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}

def mark (t r A B : Int) : Prop :=
  (t=7 ∧ 2*(A+B)<21*r-7) ∨ (t=8 ∧ 2*(A+B)<24*r-8) ∨ (t=9 ∧ A+B+9<14*r)

structure Window (t r L x y z R p q w : Int) : Prop where
  hr : 16≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=3*t*r-t+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  start : mark t r x L
  finish : mark t r R z

theorem flip (s : Window t r L x y z R p q w) : Window t r R z y x L w q p := by
  rcases s with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b⟩
  unfold mark at a b
  constructor <;> try unfold mark
  all_goals grind

def legal (t p q w : Int) : Prop := 1≤p ∧ 1≤w ∧ p+q+w≤3*t+1 ∧
    (p+q+w≤3*t → 3*t<2*q) ∧
    ((t=7 ∧ 9≤q) ∨ (t=8 ∧ 11≤q) ∨ (t=9 ∧ 12≤q))

theorem enough (s : Window t r L x y z R p q w) (m : p+q+w≤3*t+1) :
    legal t p q w := by
  have := s.hp;have := s.hq;have := s.hw;have := s.hr
  have := s.hL;have := s.hR;have hx := s.hx;have := s.hz
  have := s.first;have := s.last;have := s.triple;have := s.left;have := s.right
  have a := s.start;have b := s.finish;unfold mark at a b
  have j := Int.mul_pos s.hq s.hx
  have f : 0<2*r*q-y := by
    by_cases k : 2*r*q≤y
    · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      grind
    omega
  have h := Int.mul_nonneg (show 0≤3*t+1-q-p-w by omega) (show 0≤2*r*q-y by omega)
  have e : q*(x+z)≤(3*t+1-q)*(2*r*q-y) := by grind
  have d : p+q+w≤3*t → q*(x+z)≤(3*t-q)*(2*r*q-y) := by
    intro l
    have := Int.mul_nonneg (show 0≤3*t-q-p-w by omega) (show 0≤2*r*q-y by omega)
    grind
  have v : 1≤q := s.hq
  have q0 : 5≤q := by
    by_cases k : q≤4
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*r by omega)
      rcases (show t=7 ∨ t=8 ∨ t=9 by omega) with rfl|rfl|rfl <;> omega
    omega
  unfold legal
  by_cases k : 14≤q
  · omega
  rcases (show t=7 ∨ t=8 ∨ t=9 by omega) with rfl|rfl|rfl <;>
    rcases (show q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem large (s : Window t r L x y z R p q w) (m : p+q+w≤3*t+1)
    (h : q=w) : 2≤x := by
  have l := enough s m
  unfold legal at l
  have e : 2*q≤3*t := by omega
  have := s.last;have := s.triple;have := s.hr;have := s.hq
  have := Int.mul_nonneg (show 0≤3*t-2*q by omega) (show 0≤r by omega)
  have : 2≤q-t := by omega
  have f : y+z≤2*r*q := by
    subst w
    apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
    grind
  grind
end E612.Mid
