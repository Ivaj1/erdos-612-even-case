import TwinData
namespace E612.Twin
open Large
set_option maxHeartbeats 6800000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v : Int}

theorem central (s : Params r t n P p w b H e C j) (h : 2*K≤13*n+3) :
    t*(3*r-1)+p-2*H-(2*n*P+C)+2*n*(p-b)≤(2*r-K)*(P+b+j) := by
  have := s.steps; have z:=limits s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v⟩ := z
  have d : t*(3*r-1)+p≤2*r*P := by
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤2*P-3*t by have := s.parity;omega)
    grind
  have := Int.mul_nonneg (show 0≤n-40 by omega) (show 0≤35*b+39*j-9*P-4*(p-b) by omega)
  have := Int.mul_nonneg (show 0≤13*n+3-2*K by omega) (show 0≤P+b+j by omega)
  have := Int.mul_nonneg (show 0≤r-12*n by omega) (show 0≤b+j by omega)
  grind

theorem margins (s : Params r t n P p w b H e C j) :
    1≤2*n*P+C+H ∧ 2*n*P+C+H≤r*P ∧ r*P≤t*(3*r-1) ∧
    t*(3*r-1)+1-H-(2*n*P+C+H)≤(2*r-H)*P ∧
    Seat.Setup r t P H (t*(3*r-1)+1-H) := by
  have z := limits s;have h := s.steps;have := s.rank
  have := s.parity;have := s.window
  have f := (exterior s).1
  have a := (support s).1
  have := Int.mul_nonneg (show 0≤13*n by omega) (show 0≤P-p by omega)
  have := Int.mul_nonneg (show 0≤2*r-13*n by omega) (show 0≤P by omega)
  have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤P-2 by omega)
  have := Int.mul_nonneg (show 0≤2*n-H by omega) (show 0≤P by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤P by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤j by omega)
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤P-2 by omega)
  refine ⟨by grind,by grind,by grind,by grind,?_⟩
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤t-1 by omega)
  have : r≤t*(3*r-1) := by grind
  have : t*(3*r-1)+1-H+P-1≤2*r*P := by grind
  constructor <;> omega
end E612.Twin
