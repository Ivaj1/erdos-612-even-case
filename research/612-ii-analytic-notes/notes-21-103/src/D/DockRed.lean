import DockMixed
namespace E612.Dock
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


theorem red (s : Step r L x y z R p q w) (d : p+q+w<18) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  have hr := s.hr
  have a := paidResolved s d
  have b := mixed s d
  have c := mixed (flip s) (by omega)
  have e := together s d
  have f := together (flip s) (by omega)
  have u := lips r x L
  have v := lips r z R
  have j : 612612000*(18-p-q-w)≤shade r x L+shade r z R := by
    unfold shade
    omega
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤3*r-1 by omega)
  have := s.left;have := s.right
  rw [symm hr R z]
  have a0 := frontPay s (by omega)
  have b0 := frontPay (flip s) (by omega)
  unfold face at a0 b0;unfold cost;grind

theorem zero (s : Step r L x y z R p q w) (d : p+q+w=18) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  have := basic s (by omega);have := basic (flip s) (by omega)
  have hr := s.hr;have u := s.left;have v := s.right
  have a : shade r R z≤shade r x L := by
    have := lips r R x;have := lips r L z; unfold shade plane;omega
  have b : shade r L x≤shade r z R := by
    have := lips r R x;have := lips r L z; unfold shade plane;omega
  have c (U V : Int) (t : V≤U) : 0≤shade r U V := by
    have := lips r V U;unfold shade;omega
  have a0 := frontPay s (by omega)
  have b0 := frontPay (flip s) (by omega)
  have t0 := Int.mul_le_mul_of_nonneg_left a (show 0≤3*r-1 by omega)
  have t1 := Int.mul_le_mul_of_nonneg_left b (show 0≤3*r-1 by omega)
  have eq : cost r p q w=6-q := by unfold cost;rw [d];grind
  rw [eq]
  by_cases j : z≤R
  · have g : tent r R z≤face r R z := by unfold tent;split <;> unfold wedge <;> omega
    unfold face at a0 g;grind
  rw [symm hr R z]
  by_cases k : x≤L
  · rw [symm hr x L]
    have g : tent r L x≤face r L x := by unfold tent;split <;> unfold wedge <;> omega
    unfold face at b0 g;grind
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (c x L (by omega))
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (c z R (by omega))
  unfold face at a0 b0;grind
end E612.Dock
