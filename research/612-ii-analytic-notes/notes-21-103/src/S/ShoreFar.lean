import ShoreRed
namespace E612.Shore
set_option maxHeartbeats 31000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem far (s : Step r L x y z R p q w) (d : p+q+w≤21)
    (h : 7*(r-1)<2*(x-L)) :
    140000*(21-p-q-w)+2660*(2*q-p-w)≤curve r z-curve r L := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have l := s.left;have e := s.right;have := s.hL;have := s.hx
  have := s.triple;have := s.first
  have q0 := (low s).2.2.2 d
  have g := gains (r:=r) (x:=z) (R:=L) (by omega) (by omega)
  obtain ⟨a,b⟩ := caps s d
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 := by omega
  rcases (show q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 9000)

theorem fair (s : Step r L x y z R p q w) (d : p+q+w≤21) :
    140000*(21-p-q-w)≤lining r x L-lining r R z := by
  have := s.left;have := s.right
  have := (low s).2.2.2 d;have := s.hp;have := s.hw
  have := lips r R x;have := lips r L z
  by_cases u : 7*(r-1)<2*(x-L)
  · have := far s d u
    unfold lining fee;omega
  by_cases k : p+q+w<21
  · have := plain s k;unfold lining fee;omega
  unfold lining fee;omega

theorem paid (s : Step r L x y z R p q w) (d : p+q+w<21) :
    140000*(21-p-q-w)≤bend r x L+bend r z R := by
  have := s.left;have := s.right
  have := (low s).2.2.2 (by omega);have := s.hp;have := s.hw;have := s.hr
  have := fair s (by omega)
  have := fair (flip s) (by omega)
  unfold bend lining fee at *
  omega
end E612.Shore
