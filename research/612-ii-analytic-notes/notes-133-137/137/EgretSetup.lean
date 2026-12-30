import Std
namespace E612.Egret
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

structure Gate (r L x y z R p q w : Int) : Prop where
  hr : 16≤r ∧ r≤25
  hl : 1≤L
  hx : 1≤x
  hz : 1≤z
  he : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  lo : L=z+p-q
  hi : R=x+w-q
  t : x+y+z=21*r-7+q
  e : q*x+p*y≤2*r*p*q
  f : q*z+w*y≤2*r*w*q
  start : 2*(x+L)<21*r-7
  edge : 2*(z+R)<21*r-7

theorem Gate.rev (s : Gate r L x y z R p q w) : Gate r R z y x L w q p := by
  refine ⟨s.hr,s.he,s.hz,s.hx,s.hl,s.hw,s.hq,s.hp,s.hi,s.lo,?_,s.f,s.e,?_,?_⟩
  all_goals have :=s.t;have :=s.start;have :=s.edge;omega

def rank (q m : Int) :=
  6≤q ∧ (m≤10 → 7≤q) ∧ (m≤6 → 8≤q) ∧ (m≤2 → 9≤q) ∧ (m≤0 → 11≤q)

theorem rawLevels (s : Gate r L x y z R p q w) : rank q (p+q+w-21) := by
  have hr:=s.hr;have hq:=s.hq;have hp:=s.hp
  have v : 21*r-5≤2*y := by have :=s.t;have :=s.lo;have :=s.start;omega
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
  have add : q*(21*r-7+q-y)≤(p+w)*(2*r*q-y) := by
    have t:=s.t;have :=s.e;have :=s.f;rw [show 21*r-7+q-y=x+z by omega];grind
  have test (j : Int) (z0 : p+q+w≤j) :
      2*q*((21-2*q)*r+q-7) ≤ (j-2*q)*((4*q-21)*r+5) ∨ j≤2*q := by
    by_cases h : j≤2*q
    · exact .inr h
    have :=Int.mul_le_mul_of_nonneg_right (show p+w≤j-q by omega) (show 0≤2*r*q-y by omega)
    have :=Int.mul_nonneg (show 0≤j-2*q by omega) (show 0≤2*y-21*r+5 by omega)
    left;grind
  unfold rank
  refine ⟨low,?_,?_,?_,?_⟩
  · intro h
    have b:=test 31 (by omega)
    by_cases d : 7≤q
    · exact d
    have t : q=6 := by omega
    rcases t with rfl <;> omega
  · intro h
    have b:=test 27 (by omega)
    by_cases d : 8≤q
    · exact d
    have t : q=6 ∨ q=7 := by omega
    rcases t with rfl|rfl <;> omega
  · intro h
    have b:=test 23 (by omega)
    by_cases d : 9≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 := by omega
    rcases t with rfl|rfl|rfl <;> omega
  · intro h
    have b:=test 21 (by omega)
    by_cases d : 11≤q
    · exact d
    have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;> omega

theorem special (s : Gate r L x y z R p q w)
    (m : p+q+w=22) (q0 : q=9 ∨ (q=10 ∧ w=1)) (w0 : w≤2) :
    101*(r-1)≤20*(R-z) ∧ (q=9 → 39*r-6≤4*(R+z)) := by
  have :=s.hr; have :=s.t;have :=s.lo; have :=s.hi
  have :=s.e;have :=s.f; have :=s.start; have :=s.hw
  have d : (p=12 ∧ q=9 ∧ w=1) ∨ (p=11 ∧ q=9 ∧ w=2) ∨ (p=11 ∧ q=10 ∧ w=1) := by omega
  rcases d with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

end E612.Egret
