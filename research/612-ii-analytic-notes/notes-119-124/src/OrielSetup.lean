import HarborCycle
import HalfCore
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

structure Step (r L x y z R p q w : Int) : Prop where
  hr : 320≤r
  hl : r-5≤L
  hx : r-5≤x
  hz : r-5≤z
  he : r-5≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  lo : L=z+p-q
  hi : R=x+w-q
  t : x+y+z=27*r-9+q
  e : q*x+p*y≤2*r*p*q
  f : q*z+w*y≤2*r*w*q
  start : 2*(x+L)<27*r-9
  edge : 2*(z+R)<27*r-9

theorem Step.rev (s : Step r L x y z R p q w) : Step r R z y x L w q p := by
  refine ⟨s.hr,s.he,s.hz,s.hx,s.hl,s.hw,s.hq,s.hp,s.hi,s.lo,?_,s.f,s.e,?_,?_⟩
  all_goals have :=s.t;have :=s.start;have :=s.edge;omega

def rank (q m : Int) :=
  7≤q ∧ (m≤4 → 9≤q) ∧ (m≤3 → 10≤q) ∧ (m≤2 → 11≤q) ∧
  (m≤1 → 12≤q) ∧ (m≤0 → 14≤q)

theorem levels (s : Step r L x y z R p q w) : rank q (p+q+w-27) := by
  have hr:=s.hr;have hq:=s.hq;have hp:=s.hp
  have v : 27*r-6≤2*y := by have :=s.t;have :=s.lo;have :=s.start;omega
  have a : 1≤2*r*q-y := by
    by_cases d : 2*r*q-y≤0
    · have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      have :=Int.mul_pos hq (show 0<x by have :=s.hx;omega)
      have e:=s.e;grind
    omega
  have low : 7≤q := by
    by_cases d : q≤6
    · have :=Int.mul_le_mul_of_nonneg_left d (show 0≤r by omega)
      grind
    omega
  have add : q*(27*r-9+q-y)≤(p+w)*(2*r*q-y) := by
    have t:=s.t;have :=s.e;have :=s.f;rw [show 27*r-9+q-y=x+z by omega];grind
  have test (j : Int) (z0 : p+q+w≤j) :
      2*q*((27-2*q)*r+q-9) ≤ (j-2*q)*((4*q-27)*r+6) ∨ j≤2*q := by
    by_cases h : j≤2*q
    · exact .inr h
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤j-q by omega) (show 0≤2*r*q-y by omega)
    have :=Int.mul_nonneg (show 0≤j-2*q by omega) (show 0≤2*y-27*r+6 by omega)
    left;grind
  unfold rank
  refine ⟨low,?_,?_,?_,?_,?_⟩
  · intro h
    have b:=test 31 (by omega)
    by_cases d : 9≤q
    · exact d
    have t : q=7 ∨ q=8 := by omega
    rcases t with rfl|rfl <;> omega
  · intro h
    have b:=test 30 (by omega)
    by_cases d : 10≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 := by omega
    rcases t with rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 29 (by omega)
    by_cases d : 11≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
    rcases t with rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 28 (by omega)
    by_cases d : 12≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 27 (by omega)
    by_cases d : 14≤q
    · exact d
    have t : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem wide (s : Step r L x y z R p q w) (u : q≤12) : 2≤w := by
  have hr:=s.hr;have hq:=s.hq;have hw:=s.hw
  have v : 27*r-6≤2*y := by have :=s.t;have :=s.hi;have :=s.edge;omega
  by_cases h : w=1
  · have a:=s.f
    have :=Int.mul_le_mul_of_nonneg_left u (show 0≤r+5 by omega)
    have :=Int.mul_le_mul_of_nonneg_left s.hz (show 0≤q by omega)
    rw [h] at a
    grind
  omega

theorem deuce (s : Step r L x y z R p q w) (u : q=13) (v : p=14) : 2≤w := by
  have hr:=s.hr;have hw:=s.hw;have hz:=s.hz
  by_cases h : w=1
  · have a:=s.f
    rw [h,u] at a
    have :=s.t;have :=s.lo;have :=s.start;omega
  omega
end E612.Oriel
