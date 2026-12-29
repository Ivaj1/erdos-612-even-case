import LaneJoin
namespace E612.Twin
open Large
set_option maxHeartbeats 6800000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v : Int}

structure Params (r t n P p w b H e C j : Int) : Prop where
  rank : 500≤r
  window : t≤143 ∧ (50≤t ∧ t%2=0 ∨ 67≤t ∧ t%2=1)
  steps : 12*n≤r ∧ r≤12*n+11
  parity :
    (t%2=0 ∧ 2*P=3*t ∧ 2*b=t-12 ∧ j=4 ∧ 2*e= -t ∧ t≤2*H ∧ 2*H≤t+6) ∨
    (t%2=1 ∧ 2*P=3*t+1 ∧ 2*b=t-17 ∧ j=2 ∧ 2*e=2*r-t-1 ∧ 1≤H ∧ H≤4)
  slope : 4*b-1≤3*p ∧ 3*p≤4*b+1 ∧ p+w=2*b
  adjust : 2*C=2*r-4*n-e-3*H ∧ C%2=0

theorem choose (hr : 500≤r) (ht : t≤143) (q : 50≤t ∧ t%2=0 ∨ 67≤t ∧ t%2=1) :
    ∃ n P p w b H e C j, Params r t n P p w b H e C j := by
  let n := r/12
  let P := (3*t+1)/2
  let b := (t+1)/2-6-3*(t%2)
  let p := (4*b+1)/3
  let e := if t%2=0 then -(t/2) else r-(t+1)/2
  let L := if t%2=0 then t/2 else 1
  let H := L+((3*(2*r-4*n-e-3*L))%4)
  let C := (2*r-4*n-e-3*H)/2
  refine ⟨n,P,p,2*b-p,b,H,e,C,4-2*(t%2),hr,⟨ht,q⟩,by unfold n;omega,?_,?_,?_⟩
  · unfold H P b L e;split <;> omega
  · unfold p;omega
  unfold C H;omega

theorem limits (s : Params r t n P p w b H e C j) :
    41≤n ∧ 1≤H ∧ H≤2*n ∧ 50≤t ∧ 2≤P ∧ 1≤w ∧ w≤b ∧ b≤p ∧ p≤t ∧ t≤P ∧
    2≤j ∧ 2*n*j≤C ∧ C+H≤12*n ∧ 13*n+3≤2*r ∧
    40*(35*b+39*j-9*P-4*(p-b))≥3*(P+b+j) := by
  have := s.rank; have := s.steps; have := s.window; have := s.slope; have := s.adjust
  rcases s.parity with t|t <;> obtain ⟨_,_,_,_,_,_,_⟩ := t <;> grind

theorem exterior (s : Params r t n P p w b H e C j) :
    (2*r-1)*P=t*(3*r-1)+e ∧ 2*(2*n*P+C+H)+(P-1)*(2*r-1-4*n)=t*(3*r-1)+1-H ∧
    1-t+(2*P+1-3*t)*(2*r-1-4*n)+2*n*(3*b-3*t)+2*n*P+C<0 := by
  have := s.rank;have := s.steps;have := s.adjust
  have := limits s
  rcases s.parity with z|z <;> obtain ⟨_,f,g,_,_,_,_⟩ := z
  all_goals
    have := congrArg (fun a => r*a) f
    have := congrArg (fun a => n*a) f
    have := congrArg (fun a => n*a) g
    grind

theorem support (s : Params r t n P p w b H e C j) :
    2*(2*n*P+C+H)≤13*n*p ∧
    2*H+2*n*P+C-2*n*(p-b)≤13*n*w := by
  have := s.rank;have := s.steps;have := s.window;have := s.slope;have := s.adjust
  have := limits s
  rcases s.parity with z|z
  · have := Int.mul_nonneg (show 0≤n by omega) (show 0≤13*p-4*(P+6) by omega)
    have := Int.mul_nonneg (show 0≤n by omega) (show 0≤13*w-2*(P-p+b+7) by omega)
    grind
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤13*p-4*(P+3) by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤13*w-2*(P-p+b+3) by omega)
  grind
end E612.Twin
