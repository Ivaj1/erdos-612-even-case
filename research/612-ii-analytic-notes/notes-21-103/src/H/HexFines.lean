import HexGain
namespace E612.Hex
set_option maxHeartbeats 48000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem ordered (s : Step r L x y z R p q w) (d : p+q+w<18) (ord : w≤p) :
    612612000*(18-p-q-w)≤curve r x-curve r R+(curve r z-curve r L) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have hx := s.hx;have hz := s.hz;have hL := s.hL;have hR := s.hR
  have l := s.left;have e := s.right
  have q0 := (low s).2.2.2 (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have c := s.triple;have s1 := s.first;have s2 := s.last
  have hq := s.hq
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 := by omega
  have u : q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 := by omega
  have h1 : R≤x := by omega
  have h2 : L≤z := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases k with rfl|rfl|rfl
  all_goals try omega
  all_goals
    unfold curve
    split
    · have left := firstCurveGains hr h1
      have right := firstCurveGains hr h2
      grind (branches := 1500)
    have left := lastCurveGains hr h1
    have right := lastCurveGains hr h2
    grind (branches := 1500)

theorem paidResolved (s : Step r L x y z R p q w) (d : p+q+w<18) :
    612612000*(18-p-q-w)≤curve r x-curve r R+(curve r z-curve r L) := by
  by_cases a : w≤p
  · exact ordered s d a
  have := ordered (flip s) (by omega) (by omega)
  omega

end E612.Hex
