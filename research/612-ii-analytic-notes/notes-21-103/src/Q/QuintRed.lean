import QuintBounds
namespace E612.Quint
set_option maxHeartbeats 4600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def curve (r X : Int) := min (min (36*X) (32*X+r))
  (min (min (24*X+6*r) (16*X+14*r)) (min (6*X+29*r) (39*r)))

theorem atMost (s : Step r L x y z R p q w) (d : p+q+w<15) :
    x≤3*r ∧ (4*x≤7*r ∨ 4*x+8*z≤21*r) ∧
    (p+q+w=14 →
     (2*x≤3*r ∨ (3*x≤5*r ∧ 3*z≤5*r ∧ q≥10) ∨
      (8*z≤5*r ∧ 3≤q-p) ∨ (z≤r ∧ 4≤q-p) ∨ (2*z≤3*r ∧ 6≤q-p))) ∧
    (p+q+w=13 → 2*x≤3*r ∨ (8*z≤5*r ∧ 6≤q-p)) ∧
    (p+q+w≤12 → x≤r) ∧ (p+q+w≤11 → 8*x≤5*r) ∧
    (p+q+w≤10 → 4*x≤r) ∧
    (q=8 → p+q+w=13 → x≤r ∨ 8*z≤5*r) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := (low s).2.2.2 (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have lift (X h u v : Int)
      (d : (q-p-w)*X≤h*((2*q-15)*r+5-q)) (hh : 0≤h) (u0 : 0<u)
      (e : u*h*(2*q-15)≤v*(q-p-w)) : u*X≤v*r := by
    have := Int.mul_le_mul_of_nonneg_left d (show 0≤u by omega)
    have := Int.mul_le_mul_of_nonneg_right e (show 0≤r by omega)
    have := Int.mul_nonneg (Int.mul_nonneg (show 0≤u by omega) hh) (show 0≤q-5 by omega)
    by_cases l : v*r<u*X
    · have := Int.mul_pos (show 0<q-p-w by omega) (show 0<u*X-v*r by omega)
      grind
    omega
  have t := lift x p 1 3 a (by omega) (by omega)
  have xa := lift x p 4 7 a (by omega) (by omega)
  have xb := lift x p 1 1 a (by omega) (by omega)
  have xc := lift x p 4 3 a (by omega) (by omega)
  have xa0 := lift x p 2 3 a (by omega) (by omega)
  have xa1 := lift x p 3 5 a (by omega) (by omega)
  have xa2 := lift x p 8 5 a (by omega) (by omega)
  have xa3 := lift x p 4 1 a (by omega) (by omega)
  have za := lift z w 3 5 b (by omega) (by omega)
  have zb := lift z w 2 3 b (by omega) (by omega)
  have zc := lift z w 8 5 b (by omega) (by omega)
  have zd := lift z w 1 1 b (by omega) (by omega)
  have tt := lift (x+2*z) (p+2*w) 4 21 (by grind) (by omega) (by omega)
  clear a b lift
  rcases (show p+w=14-q ∨ p+w=13-q ∨ p+w=12-q ∨ p+w=11-q ∨ p+w≤10-q by omega) with h|h|h|h|h
  all_goals rcases (show q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl|rfl|rfl
  all_goals omega

theorem gains (hr : 0≤r) (h : R≤x) :
    0≤curve r x-curve r R ∧
    (3*x≤5*r → 6*(x-R)≤curve r x-curve r R) ∧
    (2*x≤3*r → 16*(x-R)≤curve r x-curve r R) ∧
    (x≤r → 24*(x-R)≤curve r x-curve r R) ∧
    (8*x≤5*r → 32*(x-R)≤curve r x-curve r R) ∧
    (4*x≤r → 36*(x-R)≤curve r x-curve r R) := by
  unfold curve;omega

theorem paid (s : Step r L x y z R p q w) (d : p+q+w<15) :
    96*(15-p-q-w)≤curve r x-curve r R+(curve r z-curve r L) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have l := s.left;have e := s.right
  have q0 := (low s).2.2.2 (by omega)
  have a := atMost s d;have b := atMost (flip s) (by omega)
  have f := gains (r:=r) (x:=x) (R:=R) (by omega) (by omega)
  have g := gains (r:=r) (x:=z) (R:=L) (by omega) (by omega)
  rcases (show p+q+w=14 ∨ p+q+w=13 ∨ p+q+w=12 ∨ p+q+w=11 ∨ p+q+w≤10 by omega) with k|k|k|k|k <;> omega
end E612.Quint
