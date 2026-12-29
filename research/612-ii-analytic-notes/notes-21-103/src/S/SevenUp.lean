import SevenRise
namespace E612.Seven
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem comp (s : Step r L x y z R p q w) (b : 22≤p+q+w) :
    0≤471240000*cost r p q w ∧
    (62832000*(3*r-1)+157080000)*((R-z)-(x-L))≤471240000*cost r p q w ∧
    wedge r R z-wedge r x L≤471240000*cost r p q w := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have q0 := low s
  have h := s.left;have g := s.right
  let m := p+q+w-21
  have t : 1≤m := by unfold m;omega
  have := Int.mul_le_mul_of_nonneg_left
    (show 62832000*((R-z)-(x-L))≤157080000*m by unfold m;omega) (show 0≤3*r-1 by omega)
  have dd : (R-z)-(x-L)=m+21-3*q := by unfold m;omega
  have := Int.mul_nonneg (show 0≤r-1000 by omega) (show 0≤m by omega)
  have a1 : q≤19+m := by unfold m;omega
  have eq : cost r p q w=r*m+7-q := rfl
  refine ⟨by rw [eq];grind,by rw [eq];grind,?_⟩
  have u := reserveUp s b
  by_cases cr : shade r x L=1122*(curve r x-curve r L)
  · have j : shade r R z-shade r x L≤157080000*m := by
      have := curveUp s b
      rw [cr];unfold shade m;omega
    have := Int.mul_le_mul_of_nonneg_left j (show 0≤3*r-1 by omega)
    have : face r R z-face r x L≤471240000*cost r p q w := by unfold face;grind
    unfold wedge;omega
  have z0 : shade r x L=roof r x L := by unfold shade at *;omega
  by_cases n : p=12 ∧ q=9 ∧ w=1
  · rcases n with ⟨rfl,rfl,rfl⟩
    have v := exceptional s
    have := Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤3*roof r x L-bank r x L by omega)
    have k : L≤x := by
      have := s.last;have := s.triple;have l := s.start;unfold lit at l;omega
    have := nonneg r x L
    have c : reserve r x L≤face r x L := by unfold reserve face;rw [z0];grind
    unfold wedge;omega
  have j : shade r R z-shade r x L≤157080000*m := by
    have := roofUp s b n
    rw [z0];unfold shade m;omega
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤3*r-1 by omega)
  have : face r R z-face r x L≤471240000*cost r p q w := by unfold face;grind
  unfold wedge;omega

theorem up (s : Step r L x y z R p q w) (b : 22≤p+q+w) :
    tent r R z-tent r x L≤471240000*cost r p q w := by
  have t := comp s b
  have u := comp (flip s) (by omega)
  rw [show cost r w q p=cost r p q w by unfold cost;grind] at u
  have := s.hr
  have e1 := Int.mul_sub (62832000*(3*r-1)+157080000) (R-z) (x-L)
  have e2 := Int.mul_sub (62832000*(3*r-1)+157080000) (L-x) (z-R)
  unfold tent
  split <;> split
  · omega
  · have := arms (r:=r) (A:=R) (B:=z) (by omega) (by omega)
    have := arms (r:=r) (A:=L) (B:=x) (by omega) (by omega);grind
  · have := arms (r:=r) (A:=x) (B:=L) (by omega) (by omega)
    have := arms (r:=r) (A:=z) (B:=R) (by omega) (by omega)
    omega
  · omega

theorem mainStep (s : Step r L x y z R p q w) :
    tent r R z-tent r x L≤471240000*cost r p q w := by
  by_cases c : p+q+w<21
  · exact red s c
  by_cases d : p+q+w=21
  · exact zero s d
  exact up s (by omega)
end E612.Seven
