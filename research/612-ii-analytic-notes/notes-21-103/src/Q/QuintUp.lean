import QuintTent
namespace E612.Quint
set_option maxHeartbeats 4600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem comp (s : Step r L x y z R p q w) (b : 16≤p+q+w) :
    0≤96*cost r p q w ∧
    (36*r+32)*((R-z)-(x-L))≤96*cost r p q w ∧
    face r R z-face r x L≤96*cost r p q w ∧
    reserve r R z-reserve r x L≤96*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-15
  have t : 0≤m := by unfold m;omega
  have extra : 5≤q ∨ 6≤m := by
    by_cases c : q=4 ∧ m≤5
    · rcases c with ⟨rfl,u⟩
      have v := s.start;unfold lit at v
      have y0 := s.triple;have i := s.first;have j := s.last
      have r0 : y≤8*r := by
        by_cases l : 8*r<y
        · have := Int.mul_pos hp (show 0<y-8*r by omega)
          have := s.hx;grind
        omega
      have := Int.mul_nonneg (show 0≤16-p-w by unfold m at u;omega) (show 0≤8*r-y by omega)
      grind
    omega
  have a : max 0 (R-x)+max 0 (L-z)≤2*m ∧
      8*(q-w)-28*(q-p)≤84*m ∧ max 0 (2*(p-w))≤14*m := by
    unfold m;omega
  have j : shade r R z-shade r x L≤84*m := by
    have := lips r R x;have := lips r L z
    unfold shade;omega
  have j' := Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
  have s1 := Int.mul_le_mul_of_nonneg_left
    (show (R-z)-(x-L)≤2*m by omega) (show 0≤36*r by omega)
  have dd : (R-z)-(x-L)=m+15-3*q := by unfold m;omega
  have u1 := Int.mul_nonneg (show 0≤r-27 by omega) t
  have s2 := Int.mul_le_mul_of_nonneg_left
    (show max 0 (15*r-25-2*(R+z))-max 0 (15*r-25-2*(x+L))≤max 0 (2*(p-w)) by omega)
    (show 0≤6*(r-1) by omega)
  have t2 : 26*max 0 (2*(p-w))≤16*(27*m+5-q) := by unfold m;omega
  have u2 : q≤13+m := by unfold m;omega
  have u3 : 1≤m := by unfold m;omega
  have := Int.mul_nonneg (show 0≤r-27 by omega) (show 0≤16*m-max 0 (2*(p-w)) by omega)
  have eq : cost r p q w=r*m+5-q := rfl
  rw [eq];unfold face reserve
  grind

theorem up (s : Step r L x y z R p q w) (b : 16≤p+q+w) :
    tent r R z-tent r x L≤96*cost r p q w := by
  have t := comp s b
  have u := comp (flip s) (by omega)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr
  have e1 := Int.mul_sub (36*r+32) (R-z) (x-L)
  have e2 := Int.mul_sub (36*r+32) (L-x) (z-R)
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
end E612.Quint
