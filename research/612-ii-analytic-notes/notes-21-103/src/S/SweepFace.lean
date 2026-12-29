import SweepPath
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

def okPlane (p q w : Int) : Prop :=
  2*(q-w)-13*(q-p)≤37*(p+q+w-27) ∧
  (q-w)-8*(q-p)≤37*(p+q+w-27)

def wet (p q w : Int) :=
  (p=14 ∧ q=12 ∧ w=2) ∨ (p=15 ∧ q=12 ∧ w=1) ∨
  (p=16 ∧ q=11 ∧ w=2) ∨ (p=17 ∧ q=11 ∧ w=1)

def dry (p q w : Int) :=
  (p=9 ∧ q=15 ∧ w=2) ∨ (p=10 ∧ q=15 ∧ w=1) ∨ (p=8 ∧ q=16 ∧ w=1)

theorem bright (s : Step r L x y z R p q w) (d : 27≤p+q+w) :
    okPlane p q w ∨ wet p q w := by
  have := s.hp;have := s.hw;have := minimum_cap s
  unfold okPlane wet
  by_cases h : q≤12
  · have := Slice.lowSum s h;omega
  omega

theorem dark (s : Step r L x y z R p q w) (d : p+q+w<27)
    (b : 11*(r-1)<2*x) : okPlane p q w ∨ dry p q w := by
  have hp := s.hp;have hw := s.hw
  have hr := s.hr;have hx := s.hx;have hz := s.hz
  have l := (peak s d).1
  unfold okPlane dry
  by_cases h : q≤18
  · have a := Slice.cap s d h
    unfold Slice.Cap at a
    have j : 11*(q-p-w)<2*p*(2*q-27) := by
      have c := Int.mul_pos (show 0<q-p-w by omega) (show 0<2*x-11*(r-1) by omega)
      by_cases t : 2*p*(2*q-27)≤11*(q-p-w)
      · have := nn (show 0≤11*(q-p-w)-2*p*(2*q-27) by omega) (show 0≤r-1 by omega)
        grind
      omega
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
  omega

def face (r A B : Int) := 8*A+52*B-max 0 (4*A+20*B-57*r)

theorem shear (s : Step r L x y z R p q w)
    (h : okPlane p q w ∨ dry p q w ∨ wet p q w) :
    face r x L-face r R z ≤ 148*(p+q+w-27) := by
  have hr := s.hr; have hg := s.start;unfold lit at hg
  have a := s.left;have b := s.right
  have t := s.triple;have f := s.first;have g := s.last
  have := s.hz;have := s.hR
  unfold face
  rcases h with h|h|h
  · unfold okPlane at h;omega
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem incline (s : Step r L x y z R p q w)
    (u : p+q+w<27 → 11*(r-1)<2*x) :
    face r x L-face r R z ≤ 148*(p+q+w-27) := by
  apply shear s
  by_cases d : p+q+w<27
  · rcases dark s d (u d) with e|e
    · exact .inl e
    exact .inr (.inl e)
  rcases bright s (by omega) with e|e
  · exact .inl e
  exact .inr (.inr e)

end E612.Sweep
