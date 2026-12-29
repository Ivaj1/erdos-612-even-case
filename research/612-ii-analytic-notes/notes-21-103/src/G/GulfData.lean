import GulfArm
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

structure Data (r t n P p w b H C e F : Int) : Prop where
  range : 16≤r ∧ 103≤t ∧ 2≤n ∧ 8*n≤r ∧ r≤15*n
  rem : (2*r-1)*P=t*(3*r-1)+e ∧ 0≤e ∧ e≤2*r-2
  link : 1≤H ∧ H≤4 ∧ 2*C=2*r-4*n-e-3*H ∧ C%2=0
  cut : 4*n*F≤2*r+e-H ∧ 2*r+e-H<4*n*(F+1)
  sides : b=P-t-F ∧ 4*b-1≤3*p ∧ 3*p≤4*b+1 ∧ p+w=2*b

theorem choose (hr : 16≤r) (ht : 103≤t) (hn : 2≤n) (l : 8*n≤r) (u : r≤15*n) :
    ∃ P p w b H C e F, Data r t n P p w b H C e F := by
  let d := t*(3*r-1)
  let P := (d+2*r-2)/(2*r-1)
  let e := (2*r-1)*P-d
  let H := 1+((3*(2*r-4*n-e-3))%4)
  let C := (2*r-4*n-e-3*H)/2
  let F := (2*r+e-H)/(4*n)
  let b := P-t-F
  let p := (4*b+1)/3
  refine ⟨P,p,2*b-p,b,H,C,e,F,⟨hr,ht,hn,l,u⟩,?_,?_,?_,?_⟩
  · have := Int.emod_add_mul_ediv (d+2*r-2) (2*r-1)
    have := Int.emod_nonneg (d+2*r-2) (show 2*r-1≠0 by omega)
    have := Int.emod_lt_of_pos (d+2*r-2) (show 0<2*r-1 by omega)
    refine ⟨by unfold e d;omega,?_⟩
    unfold e P;omega
  · unfold C H;omega
  · have := Int.emod_add_mul_ediv (2*r+e-H) (4*n)
    have := Int.emod_nonneg (2*r+e-H) (show 4*n≠0 by omega)
    have := Int.emod_lt_of_pos (2*r+e-H) (show 0<4*n by omega)
    unfold F;rw [Int.mul_add,Int.mul_one];omega
  unfold p;exact ⟨rfl,by omega⟩

theorem limits (s : Data r t n P p w b H C e F) :
    0≤F ∧ F≤14 ∧ 3*t+1≤2*P ∧ 155≤P ∧ 1≤w ∧ 1≤b ∧ b≤p ∧
    p≤P-3 ∧ -2*n-5≤C ∧ C≤r-2*n ∧ C+2*H≤2*r-2*n-2*n*F ∧
    (2*r-1)*(2*P-3*t)=t+2*e := by
  have := s.range;have := s.cut;have := s.sides;have := s.rem;have := s.link
  have := Int.mul_nonneg (show 0≤4*n by omega) (show 0≤1 by omega)
  have f : 0≤F ∧ F≤14 := by
    constructor
    · apply Classical.byContradiction; intro h
      have := Int.mul_nonneg (show 0≤4*n by omega) (show 0≤ -(F+1) by omega)
      grind
    apply Classical.byContradiction; intro h
    have := Int.mul_nonneg (show 0≤4*n by omega) (show 0≤F-15 by omega)
    grind
  have id : (2*r-1)*(2*P-3*t)=t+2*e := by grind
  have := Int.lt_of_mul_lt_mul_left
    (show (2*r-1)*0<(2*r-1)*(2*P-3*t) by rw [id,Int.mul_zero];omega)
    (show 0≤2*r-1 by omega)
  have : P≤2*t := by
    apply Classical.byContradiction; intro h
    have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤P-2*t by omega)
    have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤t-3 by omega)
    grind
  grind
end E612.Gulf
