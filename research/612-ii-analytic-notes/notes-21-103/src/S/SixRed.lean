import SixBounds
namespace E612.Six
set_option maxHeartbeats 5500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def curve (r A : Int) := min (min (min (34*A) (24*A+5*r)) (min (16*A+13*r) (12*A+19*r)))
  (min (min (6*A+31*r) (4*A+36*r)) (min (2*A+42*r) (49*r)))

theorem gains (hr : 0≤r) (h : R≤x) :
    0≤curve r x-curve r R ∧
    (2*x≤r → 34*(x-R)≤curve r x-curve r R) ∧
    (x≤r → 24*(x-R)≤curve r x-curve r R) ∧
    (2*x≤3*r → 16*(x-R)≤curve r x-curve r R) ∧
    (x≤2*r → 12*(x-R)≤curve r x-curve r R) ∧
    (2*x≤5*r → 6*(x-R)≤curve r x-curve r R) ∧
    (x≤3*r → 4*(x-R)≤curve r x-curve r R) ∧
    (2*x≤7*r → 2*(x-R)≤curve r x-curve r R) := by
  unfold curve;grind (branches := 1200)

theorem lips (r A B : Int) : curve r A-curve r B≤34*max 0 (A-B) := by
  unfold curve;grind (branches := 1200)

theorem plate (s : Step r L x y z R p q w) (d : p+q+w<18) :
    x≤4*r ∧ 5*(x+z)≤24*r ∧ (6*x-5*L≤20*r+5 ∨ 2*x-3*L≤6*r) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw;have := s.hL;have := s.left
  have t := s.triple;have c := s.first;have f := s.last
  have q0 := (low s).2.2.2 (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 4000)

theorem slope (hr : 64≤r) (h : B≤A) (l : 1≤B)
    (c : A≤4*r) (f : 5*(A+B)≤24*r) (g : 6*A-5*B≤20*r+5 ∨ 2*A-3*B≤6*r) :
    13*(curve r A-curve r B)≤970*r-96*A-288*B := by
  unfold curve;omega

theorem paid (s : Step r L x y z R p q w) (d : p+q+w<18) :
    96*(18-p-q-w)≤curve r x-curve r R+(curve r z-curve r L) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have l := s.left;have e := s.right
  have q0 := (low s).2.2.2 (by omega)
  have f := gains (r:=r) (x:=x) (R:=R) (by omega) (by omega)
  have g := gains (r:=r) (x:=z) (R:=L) (by omega) (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 4096)
end E612.Six
