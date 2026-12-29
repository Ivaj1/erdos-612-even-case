import SixTent
namespace E612.Six
set_option maxHeartbeats 3900000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem comp (s : Step r L x y z R p q w) (b : 19≤p+q+w) :
    0≤3744*cost r p q w ∧
    (442*(3*r-1)+1248)*((R-z)-(x-L))≤3744*cost r p q w ∧
    face r R z-face r x L≤3744*cost r p q w ∧
    reserve r R z-reserve r x L≤3744*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-18
  have t : 1≤m := by unfold m;omega
  have a : 2*(max 0 (R-x)+max 0 (L-z))≤5*m ∧
      96*(q-w)-288*(q-p)≤1248*m ∧ max 0 (2*(p-w))≤18*m := by
    unfold m;omega
  have j : shade r R z-shade r x L≤1248*m := by
    have := lips r R x;have := lips r L z
    unfold shade;omega
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤3*r-1 by omega)
  have := Int.mul_le_mul_of_nonneg_left
    (show 442*((R-z)-(x-L))≤1248*m by omega) (show 0≤3*r-1 by omega)
  have dd : (R-z)-(x-L)=m+18-3*q := by unfold m;omega
  have := Int.mul_nonneg (show 0≤r-64 by omega) (show 0≤m by omega)
  have := Int.mul_le_mul_of_nonneg_left
    (show max 0 (18*r-24-2*(R+z))-max 0 (18*r-24-2*(x+L))≤max 0 (2*(p-w)) by omega)
    (show 0≤208*(r-2) by omega)
  have a0 : 62*max 0 (2*(p-w))≤18*(64*m+6-q) := by unfold m;omega
  have a1 : q≤16+m := by unfold m;omega
  have := Int.mul_nonneg (show 0≤r-64 by omega) (show 0≤18*m-max 0 (2*(p-w)) by omega)
  have eq : cost r p q w=r*m+6-q := rfl
  rw [eq];unfold face reserve
  grind

theorem up (s : Step r L x y z R p q w) (b : 19≤p+q+w) :
    tent r R z-tent r x L≤3744*cost r p q w := by
  have t := comp s b
  have u := comp (flip s) (by omega)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr
  have e1 := Int.mul_sub (442*(3*r-1)+1248) (R-z) (x-L)
  have e2 := Int.mul_sub (442*(3*r-1)+1248) (L-x) (z-R)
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
    tent r R z-tent r x L≤3744*cost r p q w := by
  by_cases c : p+q+w<18
  · exact red s c
  by_cases d : p+q+w=18
  · exact zero s d
  exact up s (by omega)
end E612.Six
