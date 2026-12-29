import GulfJoin
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

structure Ramp (r t n P p w b H C j K : Int) : Prop where
  range : 1≤n ∧ 1≤H ∧ 1≤K ∧ K≤r ∧ 1≤w ∧ 1≤b ∧ b≤p ∧ p≤t*(3*r-1)
  route : p+w=2*b ∧ p-b≤P+j ∧ 2*n*j≤C ∧ C%2=0
  top : 2*H+2*n*P+C≤t*(3*r-1)
  edge : H+2*n*P+C≤K*p ∧ 2*H+2*n*P+C-2*n*(p-b)≤2*K*w
  center : t*(3*r-1)+p-2*H-2*n*P-C+2*(n-1)*(p-b)≤(2*r-K)*(b+P+j)

theorem enter (s : Ramp r t n P p w b H C j K) (base : 2*D=2*n*P+C)
    (i : 1≤m) (u0 : m≤n) (lower : m*(P+j)≤u) (upper : u≤D) (taken : (n-m)*(P+j)≤D-u)
    (d0 : P+j≤v) (left : (m-1)*(P+j)≤u-v)
    (kx : x=H+D+u-(n-m)*(p-b)) (ky : y=H+D-u-(n-m)*(p-b)) :
    Walk r t x y (x+w-(b+v)) (y+(b+v)-p) (p+(b+v)+w-3*t) := by
  let Z := y+(b+v)-p
  let Y := t*(3*r-1)+p-x-y
  have := s.range; have := s.route;have := s.top;have := s.edge;have := s.center
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤P+j-(p-b) by omega)
  have := Int.mul_nonneg (show 0≤n-m by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤P+j-(p-b) by omega)
  have := Int.mul_nonneg (show 0≤m by omega) (show 0≤P+j by omega)
  have := Int.mul_nonneg (show 0≤m by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤n-m by omega) (show 0≤P+j-(p-b) by omega)
  have limitsX : 1≤x ∧ x≤2*n*P+C+H ∧ 1≤Z ∧ Z≤H+D-n*(p-b) := by
    unfold Z;grind
  have := Int.mul_nonneg (show 0≤2*r-K by omega) (show 0≤v-j-P by omega)
  have := Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤n-m by omega) (show 0≤P+j by omega)
  have yz : 1≤Y ∧ Y≤(2*r-K)*(b+v) ∧ Y≤2*(t*(3*r-1)) := by unfold Y;grind
  unfold Z at limitsX
  exact step (K:=K) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) yz
end E612.Gulf
