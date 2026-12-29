import MiniTent
namespace E612.Mini
set_option maxHeartbeats 5400000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem hard (s : Step r L x y z R p q w) (d : p+q+w≥16) (c : cost r p q w<0) :
    tent r R z-tent r x L≤96*cost r p q w := by
  have hr := s.hr;have ru := s.ru;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have := s.hL;have := s.hR;have := s.left;have := s.right
  have := s.triple;have := s.first;have := s.last
  have := Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤p+q+w-16 by omega)
  unfold cost at *
  have v : p+q+w≤17 ∧ 10≤q ∧ q≤15 := by grind
  have t : r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  have a : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by grind
  have b : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by grind
  unfold tent wedge face chip reserve top ax byy
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals grind (branches := 4096)

theorem comp (s : Step r L x y z R p q w) (b : 16≤p+q+w) (c : 0≤cost r p q w) :
    (14*r+32)*((R-z)-(x-L))≤96*cost r p q w ∧
    face r R z-face r x L≤96*cost r p q w ∧
    reserve r R z-reserve r x L≤96*cost r p q w := by
  have hr := s.hr;have ru := s.ru;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have q1 : p+q+w≤20 → 5≤q := extra s
  have h := s.left;have g := s.right
  have k : 6≤r ∨ q≠7 ∨ w≠1 ∨ p≠8 := by
    by_cases t : q=7 ∧ w=1 ∧ p=8 ∧ r≤5
    · obtain ⟨rfl,rfl,rfl,t⟩ := t
      have := s.triple;have := s.first;have := s.last
      have l := s.start;unfold lit at l
      grind
    omega
  have b0 : reserve r R z-reserve r x L≤96*cost r p q w := by
    unfold reserve ax byy
    unfold cost at c ⊢
    rcases (show r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl|rfl <;> grind
  refine ⟨?_,?_,b0⟩
  · have := Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤p+q+w-16 by omega)
    have dd : (R-z)-(x-L)=p+q+w-3*q := by omega
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤2*(p+q+w-15)-((R-z)-(x-L)) by omega)
    unfold cost;grind
  let m := p+q+w-15
  have h0 : chip r R z-chip r x L≤84*m := by
    have : max 0 (R-x)+max 0 (L-z)≤2*m ∧
        8*(q-w)-28*(q-p)≤84*m := by unfold m;omega
    unfold chip;omega
  have := Int.mul_le_mul_of_nonneg_left h0 (show 0≤r by omega)
  have := Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤m by unfold m;omega)
  unfold m at *
  unfold cost face;grind

theorem up (s : Step r L x y z R p q w) (b : 16≤p+q+w) :
    tent r R z-tent r x L≤96*cost r p q w := by
  by_cases c : cost r p q w<0
  · exact hard s b c
  have t := comp s b (by omega)
  have u := comp (flip s) (by omega) (by unfold cost at *;grind)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr
  have e1 := Int.mul_sub (14*r+32) (R-z) (x-L)
  have e2 := Int.mul_sub (14*r+32) (L-x) (z-R)
  unfold tent
  split <;> split
  · unfold wedge;omega
  · have := arms (r:=r) (A:=R) (B:=z) (by omega) (by omega)
    have := arms (r:=r) (A:=L) (B:=x) (by omega) (by omega);grind
  · have := arms (r:=r) (A:=x) (B:=L) (by omega) (by omega)
    have := arms (r:=r) (A:=z) (B:=R) (by omega) (by omega)
    omega
  · unfold wedge;omega

theorem mainStep (s : Step r L x y z R p q w) :
    tent r R z-tent r x L≤96*cost r p q w := by
  by_cases c : p+q+w<15
  · exact red s c
  by_cases d : p+q+w=15
  · exact zero s d
  exact up s (by omega)
end E612.Mini
