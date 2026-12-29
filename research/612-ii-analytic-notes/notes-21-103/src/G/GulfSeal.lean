import GulfData
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem finish (s : Data r t n P p w b H C e F)
    (lo : 1≤K) (hi : K≤r) (low : -3≤j) (rate : 2*n*j≤C)
    (edge : H+2*n*P+C≤K*p ∧ 2*H+2*n*P+C-2*n*(p-b)≤2*K*w)
    (center : t*(3*r-1)+p-2*H-2*n*P-C+2*(n-1)*(p-b)≤(2*r-K)*(b+P+j)) :
    Counter r t := by
  have := s.range;have := s.cut;have := s.sides;have := s.rem;have := s.link
  have := limits s
  have := Int.mul_nonneg (show 0≤2*r-2*n-2 by omega) (show 0≤P-4 by omega)
  have := Int.mul_nonneg (show 0≤2*n+1-H by omega) (show 0≤P-4 by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤P by omega)
  have d : 2*H+2*n*P+C+P≤t*(3*r-1) := by grind
  have z : Ramp r t n P p w b H C j K :=
    ⟨by grind,by grind,by grind,edge,center⟩
  have a : Seat.Setup r t P H (t*(3*r-1)+1-H) := by constructor <;> grind
  have := congrArg (fun x => n*x) s.sides.1
  apply cycle (k:=2*r-1-4*n) z a (by omega) (by grind) (by grind)
  grind
end E612.Gulf
