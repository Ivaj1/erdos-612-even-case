import Elastic
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}

def hard (p q w : Int) := 32*(p+q+w-27)<loss (q-w)+loss (q-p)

theorem high (s : Step r L x y z R p q w) (t : hard p q w) (h : 13≤q) :
    14≤q ∧ p+q+w≤28 ∧ 0≤q-p ∧ 0≤q-w ∧
    (9*(r-1)≤x → q-p≤3*(q-w)) := by
  have g := minimum_cap s
  have pp := s.hp; have ww := s.hw
  have a : p+q+w≤28 ∧ p≤q ∧ w≤q := by unfold hard loss at t; omega
  have k : 14≤q := by unfold hard loss at t; omega
  refine ⟨k,a.1,by omega,by omega,?_⟩
  intro e
  by_cases l : p≤4
  · have u := s.first; have hy := s.hy; have hr := s.hr
    have := Seams.nn (show 0≤p by omega) (show 0≤y by omega)
    have := Seams.nn (show 0≤4-p by omega) (show 0≤2*r*q by have := Seams.nn (show 0≤r by omega) (show 0≤q by omega);grind)
    have := Int.mul_pos (show 0<q by omega) (show 0<x-8*r by omega)
    grind
  omega

theorem lowSum (s : Step r L x y z R p q w) (h : q≤12) :
    (q=7 ∧ 40≤p+w) ∨ (q=8 ∧ 38≤p+w) ∨ (q=9 ∧ 26≤p+w) ∨
    (q=10 ∧ 21≤p+w) ∨ (q=11 ∧ 18≤p+w) ∨ (q=12 ∧ 16≤p+w) := by
  obtain ⟨l,b,k,m⟩ := sum_pair s
  have hr := s.hr
  have bound (c : Int) (t : p+w≤c) : q*(x+z)≤c*(x+z+(2*q-27)*r+9-q) := by
    have := Seams.nn (show 0≤c-p-w by omega) k
    grind
  by_cases g : q=7
  · left; refine ⟨g,?_⟩; by_cases d : p+w≤39
    · have := bound 39 d; subst q; omega
    omega
  by_cases g : q=8
  · right; left; refine ⟨g,?_⟩; by_cases d : p+w≤37
    · have := bound 37 d; subst q; omega
    omega
  by_cases g : q=9
  · right; right; left; refine ⟨g,?_⟩; by_cases d : p+w≤25
    · have := bound 25 d; subst q; omega
    omega
  by_cases g : q=10
  · right; right; right; left; refine ⟨g,?_⟩; by_cases d : p+w≤20
    · have := bound 20 d; subst q; omega
    omega
  by_cases g : q=11
  · right; right; right; right; left; refine ⟨g,?_⟩; by_cases d : p+w≤17
    · have := bound 17 d; subst q; omega
    omega
  have g : q=12 := by omega
  have := minimum_cap s
  omega

theorem far (s : Step r L x y z R p q w) (t : hard p q w) (h : q≤12) (o : w≤p) :
    0≤q-w ∧ 8*(r-1)≤R ∧ loss (q-p)≤32*(p+q+w-27)+6*(q-w) := by
  have h' := lowSum s h
  have pp := s.hp; have ww := s.hw
  have k : (q=9 ∧ p+w≤26 ∧ w≤1) ∨ (q=10 ∧ p+w≤23 ∧ w≤3) ∨
      (q=11 ∧ p+w≤20 ∧ w≤3) ∨ (q=12 ∧ p+w≤17 ∧ w≤2) := by
    unfold hard loss at t;omega
  refine ⟨by omega,?_,by unfold loss;unfold hard loss at t;omega⟩
  obtain ⟨l,b,e,m⟩ := sum_pair s
  have hr := s.hr; have eq := s.right; have t' := s.triple; have z' := s.last
  have bound (c d : Int) (hm : p+w≤c) (hw : w≤d) :
      q*(x+z)≤c*(x+z+(2*q-27)*r+9-q) ∧ q*z≤d*(x+z+(2*q-27)*r+9-q) := by
    have := Seams.nn (show 0≤c-p-w by omega) e
    have := Seams.nn (show 0≤d-w by omega) e
    have zz : q*z≤w*(x+z+(2*q-27)*r+9-q) := by
      rw [show x+z+(2*q-27)*r+9-q=2*r*q-y by grind];grind
    constructor <;> grind
  rcases k with v|v|v|v
  · obtain ⟨rfl,m,w⟩ := v; have := bound 26 1 m w; omega
  · obtain ⟨rfl,m,w⟩ := v; have := bound 23 3 m w; omega
  · obtain ⟨rfl,m,w⟩ := v; have := bound 20 3 m w; omega
  obtain ⟨rfl,m,w⟩ := v; have := bound 17 2 m w; omega

end E612.Spine
