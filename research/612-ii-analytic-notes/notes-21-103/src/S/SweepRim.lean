import SweepRamp
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

-- Two coordinate bands. Width estimates are used jointly.
def terrain (N x z p q w : Int) :=
  (p+q+w=26 ∧
    ((12≤q-w ∧ x≤6*N) ∨ (5≤q-p ∧ 4*z≤3*N) ∨ (6≤q-p ∧ 4*z≤7*N))) ∨
  (p+q+w=25 ∧ 12≤q-w ∧ x≤6*N ∧ 6≤q-p ∧ 4*z≤7*N)

theorem steep (s : Step r L x y z R p q w) (d : p+q+w<27)
    (b : 21*(r-1)<4*x) : terrain (r-1) x z p q w := by
  have hp := s.hp;have hw := s.hw
  have hr := s.hr;have hx := s.hx;have hz := s.hz
  have l := (peak s d).1
  unfold terrain
  by_cases h : q≤18
  · have a := Slice.cap s d h
    have f := Slice.cap (flip s) (by omega) h
    unfold Slice.Cap at a f
    have j : 21*(q-p-w)<4*p*(2*q-27) := by
      have c := Int.mul_pos (show 0<q-p-w by omega) (show 0<4*x-21*(r-1) by omega)
      by_cases t : 4*p*(2*q-27)≤21*(q-p-w)
      · have := nn (show 0≤21*(q-p-w)-4*p*(2*q-27) by omega) (show 0≤r-1 by omega)
        grind
      omega
    have lift (A B h k : Int) (a1 : (q-p-w)*A≤h*(2*q-27)*(r-1))
        (a2 : 0<B) (a3 : B*h*(2*q-27)≤k*(q-p-w)) : B*A≤k*(r-1) := by
      have e := Int.mul_le_mul_of_nonneg_left a1 (show 0≤B by omega)
      have c := Int.mul_le_mul_of_nonneg_right a3 (show 0≤r-1 by omega)
      by_cases t : k*(r-1)<B*A
      · have := Int.mul_pos (show 0<q-p-w by omega) (show 0<B*A-k*(r-1) by omega)
        grind
      omega
    rw [show q-w-p=q-p-w by omega] at f
    have i0 := lift x 1 p 6 a (by omega)
    have j0 := lift z 4 w 3 f (by omega)
    have k0 := lift z 4 w 7 f (by omega)
    clear lift a f
    rcases (show p+w=26-q ∨ p+w=25-q ∨ p+w≤24-q by omega) with e|e|e
    all_goals rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  have i := (sum_pair s).2.2.2
  have hs : x+z≤(p+w)*(r-1) := by
    have := Int.mul_nonneg (show 0≤q-18 by omega) (show 0≤p+w by omega)
    have c := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤r-1 by omega)
    have v := Int.mul_le_mul_of_nonneg_left (show q-18≤r-1 by omega) (show 0≤p+w by omega)
    by_cases u : x+z>(p+w)*(r-1)
    · have := Int.mul_pos (show 0<q-p-w by omega) (show 0<x+z-(p+w)*(r-1) by omega)
      have := Int.mul_nonneg (show 0≤p+w by omega) c
      grind
    omega
  have m : 6≤p+w := by
    by_cases u : p+w≤5
    · have := Int.mul_le_mul_of_nonneg_right u (show 0≤r-1 by omega)
      omega
    omega

  have c : (q=19 ∧ p≤6) ∨ (q=20 ∧ p≤5) := by omega
  obtain ⟨_,_,u,_⟩ := sum_pair s
  have t := s.triple;have e := s.first
  have := congrArg (fun l => p*l) t
  have hi : x+z≤7*(r-1) := Int.le_trans hs (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
  have := s.last
  have a1 : q*x≤p*(x+z+(2*q-27)*r+9-q) := by grind
  have a2 : p≤5 → q*x≤5*(x+z+(2*q-27)*r+9-q) := by
    intro j;have := nn (show 0≤5-p by omega) u;grind
  rcases c with ⟨rfl,c⟩|⟨rfl,c⟩
  · have j : p=6 := by omega
    have h1 : w=1 := by omega
    subst p w; omega
  omega

theorem decline (s : Step r L x y z R p q w) (d : p+q+w<27) :
    R+3≤x ∧ L+3≤z ∧ price r R z≤price r x L := by
  have := s.left;have := s.right;have := s.hp;have := s.hw
  have := (minimum_cap s).1 (by omega)
  have := firm (N:=r-1) (x:=R) (y:=x)
  have := firm (N:=r-1) (x:=L) (y:=z)
  unfold price;omega

def threshold (N : Int) := 6*N-reach N+12

theorem rim (s : Step r L x y z R p q w) (d : p+q+w<27) (h : 66≤r)
    (b : threshold (r-1)≤x) :
    price r R z-price r x L≤120*(p+q+w-27) := by
  have a := steep s d (by unfold threshold reach at b;omega)
  have j := decline s d
  have e := s.left; have g := s.right
  have l : 0≤low (r-1) z-low (r-1) L ∧ 0≤low (r-1) x-low (r-1) R := by
    unfold low;omega
  have f : 0≤high (r-1) z-high (r-1) L ∧ 0≤high (r-1) x-high (r-1) R := by
    unfold high;omega
  have c : (12≤q-w ∧ x≤6*(r-1)) → 12≤high (r-1) x-high (r-1) R := by
    unfold threshold at b;unfold high;omega
  have k : ((5≤q-p ∧ 4*z≤3*(r-1)) ∨ (6≤q-p ∧ 4*z≤7*(r-1))) →
      120≤low (r-1) z-low (r-1) L := by
    unfold low roof;omega
  unfold terrain at a;unfold price toll;omega

end E612.Sweep
