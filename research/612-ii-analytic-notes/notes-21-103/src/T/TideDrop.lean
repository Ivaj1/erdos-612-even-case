import TideCurve
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

theorem drop (s : Step r L x y z R p q w) (d : p+q+w<27) :
    6000*(27-p-q-w)≤curve r x-curve r R+(curve r z-curve r L) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have l := s.left;have e := s.right
  have q0 := lowTotal s (by omega)
  have f := gains (r:=r) (x:=x) (R:=R) (by omega) (by omega)
  have g := gains (r:=r) (x:=z) (R:=L) (by omega) (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have j : (p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11) := by omega
  have k : (w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11) := by omega
  rcases (show (q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24) by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 15000)

end E612.Tide
