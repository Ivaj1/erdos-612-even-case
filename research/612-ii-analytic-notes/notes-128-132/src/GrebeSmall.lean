import GrebeSetup
namespace E612.Grebe
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem rawSize (s : Gate r L x y z R p q w) (m0 : p+q+w≤24) :
    13≤q ∧ 1≤w ∧ 1≤p ∧ x≤p*r ∧ z≤w*r ∧ x+L≤11*r := by
  have hq:=(rawLevels s).2.2.2.2 (by omega)
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr
  have b : q*(x+z)≤(p+w)*(2*r*q-y) := by have :=s.e;have :=s.f;grind
  have t:=s.t
  have a : (q-p-w)*(2*r*q-y)≤q*((2*q-24)*r+8-q) := by
    rw [show (2*q-24)*r+8-q=2*r*q-y-(x+z) by grind];grind
  have d : 2*r*q-y≤q*r := by
    have h := Int.mul_le_mul_of_nonneg_right (show 2*q-24≤q-p-w by omega) (show 0≤r by omega)
    have c:=Int.mul_le_mul_of_nonneg_left h (show 0≤q by omega)
    have e:=Int.mul_nonneg (show 0≤q by omega) (show 0≤q-8 by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q-p-w by omega)
    grind
  have l : x≤p*r := by
    have :=Int.mul_le_mul_of_nonneg_left d (show 0≤p by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    have :=s.e;grind
  have u : z≤w*r := by
    have :=Int.mul_le_mul_of_nonneg_left d (show 0≤w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    have :=s.f;grind

  have z1:=Int.mul_le_mul_of_nonneg_right (show p+w≤11 by omega) (show 0≤r by omega)
  rw [Int.add_mul] at z1
  have :=s.lo;omega

end E612.Grebe
