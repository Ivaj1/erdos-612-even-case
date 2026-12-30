import HarborCycle
import HalfCore
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

structure Gate (r L x y z R p q w : Int) : Prop where
  hr : 200≤r
  hl : 1≤L
  hx : 1≤x
  hz : 1≤z
  he : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  lo : L=z+p-q
  hi : R=x+w-q
  t : x+y+z=24*r-8+q
  e : q*x+p*y≤2*r*p*q
  f : q*z+w*y≤2*r*w*q
  start : 2*(x+L)<24*r-8
  edge : 2*(z+R)<24*r-8

structure Step (r L x y z R p q w : Int) : Prop extends Gate r L x y z R p q w where
  unitR : p+q+w≤24 → w=1 → x≤4*r+L+2
  unitL : p+q+w≤24 → p=1 → z≤4*r+R+2

theorem Gate.rev (s : Gate r L x y z R p q w) : Gate r R z y x L w q p := by
  refine ⟨s.hr,s.he,s.hz,s.hx,s.hl,s.hw,s.hq,s.hp,s.hi,s.lo,?_,s.f,s.e,?_,?_⟩
  all_goals have :=s.t;have :=s.start;have :=s.edge;omega

theorem Step.rev (s : Step r L x y z R p q w) : Step r R z y x L w q p :=
  ⟨s.toGate.rev,fun h=>s.unitL (by omega),fun h=>s.unitR (by omega)⟩

def rank (q m : Int) :=
  6≤q ∧ (m≤6 → 9≤q) ∧ (m≤2 → 10≤q) ∧ (m≤1 → 11≤q) ∧ (m≤0 → 13≤q)

theorem rawLevels (s : Gate r L x y z R p q w) : rank q (p+q+w-24) := by
  have hr:=s.hr;have hq:=s.hq;have hp:=s.hp
  have v : 24*r-6≤2*y := by have :=s.t;have :=s.lo;have :=s.start;omega
  have a : 1≤2*r*q-y := by
    by_cases d : 2*r*q-y≤0
    · have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      have :=Int.mul_pos hq (show 0<x by have :=s.hx;omega)
      have e:=s.e;grind
    omega
  have low : 6≤q := by
    by_cases d : q≤5
    · have :=Int.mul_le_mul_of_nonneg_left d (show 0≤r by omega)
      grind
    omega
  have add : q*(24*r-8+q-y)≤(p+w)*(2*r*q-y) := by
    have t:=s.t;have :=s.e;have :=s.f;rw [show 24*r-8+q-y=x+z by omega];grind
  have test (j : Int) (z0 : p+q+w≤j) :
      2*q*((24-2*q)*r+q-8) ≤ (j-2*q)*((4*q-24)*r+6) ∨ j≤2*q := by
    by_cases h : j≤2*q
    · exact .inr h
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤j-q by omega) (show 0≤2*r*q-y by omega)
    have :=Int.mul_nonneg (show 0≤j-2*q by omega) (show 0≤2*y-24*r+6 by omega)
    left;grind
  unfold rank
  refine ⟨low,?_,?_,?_,?_⟩
  · intro h
    have b:=test 30 (by omega)
    by_cases d : 9≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 := by omega
    rcases t with rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 26 (by omega)
    by_cases d : 10≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 := by omega
    rcases t with rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 25 (by omega)
    by_cases d : 11≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 24 (by omega)
    by_cases d : 13≤q
    · exact d
    have z : q≠12 := by
      intro u
      have :=Int.mul_le_mul_of_nonneg_right (show p+w≤q by omega) (show 0≤2*r*q-y by omega)
      rw [u] at add
      grind
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
theorem levels (s : Step r L x y z R p q w) : rank q (p+q+w-24) :=
  rawLevels s.toGate
end E612.Myrtle
