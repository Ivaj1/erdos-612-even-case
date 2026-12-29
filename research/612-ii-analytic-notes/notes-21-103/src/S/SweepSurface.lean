import SweepFilter
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

def outer1 (r A B : Int) := 161772*(27*r-9-2*A-B)
def outer2 (r A B : Int) := 311100*(14*r-9-A-B)
def outer3 (r A B : Int) := 103700*(41*r-27-3*A-2*B)
def plank (r A B : Int) := 5100*(542*r-26*A-169*B)-4044300
def wedge (r A B : Int) := plank r A B+19500*max 0 (13*B-A-r-8)
def shelter (r A B : Int) := min (min (outer1 r A B) (outer1 r B A))
  (min (outer2 r A B) (outer3 r A B))
def credit (r A B : Int) := min (shelter r A B) (wedge r A B)-21232575

theorem closed (s : Step r L x y z R p q w) (d : p+q+w≤27) :
    credit r x L=wedge r x L-21232575 := by
  have := s.hz;have := s.hx;have := s.left;have := (minimum_cap s).1 d;have := s.hw
  have t := Loop.axis s d
  have g := Loop.firstZone s d; have l := s.hL;have hr := s.hr
  unfold credit shelter outer1 outer2 outer3 wedge plank
  omega

theorem corner (s : Step r L x y z R p q w) (d : p+q+w=27) :
    wedge r R z≤wedge r x L := by
  have hp := s.hp;have hw := s.hw;have f := s.left;have g := s.right
  have k := (minimum_cap s).1 (by omega)
  have u : (p=12 ∧ q=14 ∧ w=1) ∨ q-w≤4*(q-p) := by omega
  unfold wedge plank
  rcases u with ⟨rfl,rfl,rfl⟩|u
  · have := s.triple;have := s.last;omega
  omega

theorem costOne (s : Step r L x y z R p q w) (d : 28≤p+q+w) :
    wedge r R z-wedge r x L≤4044300*(p+q+w-27) ∧
    shelter r R z-shelter r x L≤4044300*(p+q+w-27) := by
  have hp := s.hp;have hw := s.hw;have f := s.left;have g := s.right
  have hr := s.hr
  have v : 13≤q ∨ (q=12 ∧ 16≤p+w) ∨ (q=11 ∧ 18≤p+w) ∨
      (q=10 ∧ 21≤p+w) ∨ (q=9 ∧ 26≤p+w) ∨ (7≤q ∧ 38≤p+w) := by
    by_cases u : q≤12
    · have := Slice.lowSum s u;omega
    omega
  have a : p-w≤13*(p+q+w-27) ∨ L≤r := by
    by_cases a : p-w≤13*(p+q+w-27)
    · exact .inl a
    have b : p=15 ∧ q=12 ∧ w=1 := by omega
    rcases b with ⟨rfl,rfl,rfl⟩
    have := s.triple;have := s.last;have := s.start
    unfold lit at *;omega
  constructor
  · unfold wedge plank;omega
  have b : 2*(q-w)-(q-p)≤25*(p+q+w-27) ∧
      (q-w)-2*(q-p)≤25*(p+q+w-27) ∧
      3*(q-w)-2*(q-p)≤39*(p+q+w-27) := by omega
  unfold shelter outer1 outer2 outer3
  omega

theorem carry (s : Step r L x y z R p q w) (d : 27≤p+q+w) :
    credit r R z-credit r x L≤4044300*(p+q+w-27) := by
  by_cases u : 28≤p+q+w
  · have := costOne s u;unfold credit;omega
  rw [closed s (by omega)]
  have := corner s (by omega);unfold credit;omega

end E612.Sweep
