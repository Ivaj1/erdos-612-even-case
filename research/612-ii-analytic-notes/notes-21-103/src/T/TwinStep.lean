import TwinLimit
namespace E612.Twin
open Large
set_option maxHeartbeats 6800000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v : Int}

theorem enter (s : Params r t n P p w b H e C j) (base : 2*D=2*n*P+C)
    (i : 1≤m) (u0 : m≤n) (lower : m*(P+j)≤u) (upper : u≤D) (taken : (n-m)*(P+j)≤D-u)
    (d0 : P+j≤v) (left : (m-1)*(P+j)≤u-v)
    (kx : x=H+D+u-(n-m)*(p-b)) (ky : y=H+D-u-(n-m)*(p-b)) :
    Lane.tests r t p (b+v) w x y := by
  let K := (13*n+3)/2
  let Z := y+(b+v)-p
  let Y := t*(3*r-1)+p-x-y
  have z := limits s; have f := s.slope
  have := s.adjust
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤P+j-(p-b) by omega)
  have := Int.mul_nonneg (show 0≤n-m by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤P+j-(p-b) by omega)
  have := Int.mul_nonneg (show 0≤m by omega) (show 0≤P+j by omega)
  have := Int.mul_nonneg (show 0≤m by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤j by omega)
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤p-b by omega)
  have := Int.mul_nonneg (show 0≤n-m by omega) (show 0≤P+j-(p-b) by omega)
  have limitsX : 1≤x ∧ x≤2*n*P+C+H ∧ 1≤Z ∧ Z≤H+D-n*(p-b) := by
    unfold Z;grind
  obtain ⟨l,h,g,_⟩ := margins s
  have ym : 1≤Y ∧ Y≤2*(t*(3*r-1)) := by
    have := Int.mul_nonneg (show 0≤r-4*n by have := s.steps;omega) (show 0≤P by omega)
    have := s.steps
    have := Int.mul_nonneg (show 0≤n by omega) (show 0≤P-8 by have := s.parity;omega)
    unfold Y;grind
  have a : 13*n+2≤2*K ∧ 2*K≤13*n+3 ∧ K≤r := by unfold K;omega
  have c := central s a.2.1
  have b0 := support s
  have := Int.mul_nonneg (show 0≤2*K-13*n-2 by omega) (show 0≤p by omega)
  have := Int.mul_nonneg (show 0≤2*K-13*n-2 by omega) (show 0≤w by omega)
  have := Int.mul_nonneg (show 0≤r-K by omega) (show 0≤p by omega)
  have := Int.mul_nonneg (show 0≤r-K by omega) (show 0≤w by omega)
  have px : x+p-1≤K*p ∧ Z+w-1≤K*w ∧ x≤r*p ∧ Z≤r*w := by grind
  have := Int.mul_nonneg (show 0≤2*r-K by omega) (show 0≤v-j-P by omega)
  have py : Y≤(2*r-K)*(b+v) := by unfold Y;grind
  have := Int.mul_le_mul_of_nonneg_left px.1 (show 0≤b+v by omega)
  have := Int.mul_le_mul_of_nonneg_left px.2.1 (show 0≤b+v by omega)
  have := Int.mul_le_mul_of_nonneg_left py (show 0≤p by omega)
  have := Int.mul_le_mul_of_nonneg_left py (show 0≤w by omega)
  unfold Lane.tests
  change 1≤x ∧ x≤r*p ∧ x≤2*(t*(3*r-1)) ∧ 1≤Z ∧ Z≤r*w ∧ Z≤2*(t*(3*r-1)) ∧
    1≤Y ∧ Y≤2*(t*(3*r-1)) ∧ (b+v)*(x+p-1)+p*Y≤2*r*p*(b+v) ∧ (b+v)*(Z+w-1)+w*Y≤2*r*w*(b+v)
  grind
end E612.Twin
