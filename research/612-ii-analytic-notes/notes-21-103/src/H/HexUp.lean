import HexFaces
namespace E612.Hex
set_option maxHeartbeats 3900000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem comp (s : Step r L x y z R p q w) (b : 19≤p+q+w) :
    0≤1837836000*cost r p q w ∧
    (232792560*(3*r-1)+612612000)*((R-z)-(x-L))≤1837836000*cost r p q w ∧
    face r R z-face r x L≤1837836000*cost r p q w ∧
    reserve r R z-reserve r x L≤1837836000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-18
  have t : 1≤m := by unfold m;omega
  have a : 2*(max 0 (R-x)+max 0 (L-z))≤5*m ∧
      q-w-3*(q-p)≤13*m ∧ max 0 (p-w)≤9*m := by
    unfold m;omega
  have j : shade r R z-shade r x L≤612612000*m := by
    have := lips r R x;have := lips r L z
    have e : max 0 (plane r R z)-max 0 (plane r x L)≤612612000*m := by
      unfold plane;split
      · by_cases c : p=10 ∧ q=8 ∧ w=1
        · rcases c with ⟨rfl,rfl,rfl⟩
          have := s.triple;have := s.first;have := s.last;unfold m;omega
        unfold m;omega
      omega
    unfold shade;omega
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤3*r-1 by omega)
  have := Int.mul_le_mul_of_nonneg_left
    (show 232792560*((R-z)-(x-L))≤612612000*m by omega) (show 0≤3*r-1 by omega)
  have dd : (R-z)-(x-L)=m+18-3*q := by unfold m;omega
  have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤m by omega)
  have := Int.mul_le_mul_of_nonneg_left
    (show max 0 (9*r-10-R-z)-max 0 (9*r-10-x-L)≤max 0 (p-w) by omega)
    (show 0≤204204000*(r-2) by omega)
  have a0 : 14*max 0 (p-w)≤9*(16*m+6-q) := by unfold m;omega
  have a1 : q≤16+m := by unfold m;omega
  have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤9*m-max 0 (p-w) by omega)
  have eq : cost r p q w=r*m+6-q := rfl
  rw [eq];unfold face reserve
  grind

theorem up (s : Step r L x y z R p q w) (b : 19≤p+q+w) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  have t := comp s b
  have u := comp (flip s) (by omega)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr
  have e1 := Int.mul_sub (232792560*(3*r-1)+612612000) (R-z) (x-L)
  have e2 := Int.mul_sub (232792560*(3*r-1)+612612000) (L-x) (z-R)
  unfold tent
  split <;> split
  · unfold wedge;omega
  · have := arms (r:=r) (A:=R) (B:=z) (by omega) (by omega)
    have := arms (r:=r) (A:=L) (B:=x) (by omega) (by omega);grind
  · have := arms (r:=r) (A:=x) (B:=L) (by omega) (by omega)
    have := arms (r:=r) (A:=z) (B:=R) (by omega) (by omega)
    omega
  · unfold wedge;omega

end E612.Hex
