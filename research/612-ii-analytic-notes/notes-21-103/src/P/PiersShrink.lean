import PiersCut
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem cases3 (s : Step 3 L x y z R p q w) (d : cost 3 p q w<0) (o : w≤p) :
    p=5 ∧ q=10 ∧ w=4 ∨
      p=6 ∧ q=10 ∧ w=3 ∨
      p=7 ∧ q=10 ∧ w=2 ∨
      p=4 ∧ q=11 ∧ w=4 ∨
      p=5 ∧ q=11 ∧ w=3 := by
  obtain ⟨h,k,u,v,b,j,l⟩ := shrink s d (by decide)
  have hl := s.hL;have hz := s.hz;have hw := s.hw;have g := s.left
  have h1 := Int.mul_le_mul_of_nonneg_left (show q-p+1≤z by omega) (show 0≤q-p-w by omega)
  have ci : (q-p-w)*(q-p+1)≤w*((2*q-18)*3+6-q) := by omega
  clear s j l h1 g hl hz
  unfold cost at d
  have pw : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  have ww : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals grind (branches := 2400)

theorem cases4 (s : Step 4 L x y z R p q w) (d : cost 4 p q w<0) (o : w≤p) :
    p=4 ∧ q=10 ∧ w=4 ∨
      p=5 ∧ q=10 ∧ w=3 ∨
      p=4 ∧ q=11 ∧ w=3 ∨
      p=4 ∧ q=11 ∧ w=4 ∨
      p=5 ∧ q=11 ∧ w=3 ∨
      p=6 ∧ q=11 ∧ w=2 ∨
      p=4 ∧ q=12 ∧ w=3 := by
  obtain ⟨h,k,u,v,b,j,l⟩ := shrink s d (by decide)
  have hl := s.hL;have hz := s.hz;have hw := s.hw;have g := s.left
  have h1 := Int.mul_le_mul_of_nonneg_left (show q-p+1≤z by omega) (show 0≤q-p-w by omega)
  have ci : (q-p-w)*(q-p+1)≤w*((2*q-18)*4+6-q) := by omega
  clear s j l h1 g hl hz
  unfold cost at d
  have pw : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  have ww : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals grind (branches := 2400)

theorem cases5 (s : Step 5 L x y z R p q w) (d : cost 5 p q w<0) (o : w≤p) :
    p=4 ∧ q=10 ∧ w=4 ∨
      p=5 ∧ q=10 ∧ w=3 ∨
      p=6 ∧ q=10 ∧ w=2 ∨
      p=3 ∧ q=11 ∧ w=3 ∨
      p=4 ∧ q=11 ∧ w=3 ∨
      p=5 ∧ q=11 ∧ w=2 ∨
      p=3 ∧ q=12 ∧ w=3 ∨
      p=4 ∧ q=12 ∧ w=3 ∨
      p=5 ∧ q=12 ∧ w=2 ∨
      p=3 ∧ q=13 ∧ w=3 := by
  obtain ⟨h,k,u,v,b,j,l⟩ := shrink s d (by decide)
  have hl := s.hL;have hz := s.hz;have hw := s.hw;have g := s.left
  have h1 := Int.mul_le_mul_of_nonneg_left (show q-p+1≤z by omega) (show 0≤q-p-w by omega)
  have ci : (q-p-w)*(q-p+1)≤w*((2*q-18)*5+6-q) := by omega
  clear s j l h1 g hl hz
  unfold cost at d
  have pw : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  have ww : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals grind (branches := 2400)

end E612.Piers
