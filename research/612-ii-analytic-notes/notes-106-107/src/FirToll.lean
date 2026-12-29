import LaneJoin
import BirchGap
namespace E612.Fir
open Large
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W D A : Int}

def fits (r x y p q : Int) :=
  q*x+p*y+(p-1)*(q-p)≤2*r*p*q

theorem corner (hx : 1≤x) (hp : 1≤p) (pq : p≤q) (h : fits r x y p q) :
    x+y≤num x p*p+(2*r-num x p)*q := by
  have u:=(ceil_spec hx hp).2.2.2
  have v:=Int.mul_le_mul_of_nonneg_right u (show 0≤q-p by omega)
  have a : (x+y)*p≤(num x p*p+(2*r-num x p)*q)*p := by unfold fits at h;grind
  exact Int.le_of_mul_le_mul_right a (by omega)

theorem advance (hx : 1≤x) (hp : 1≤p) (hy : 1≤y) (pq : p≤q)
    (h : fits r x y p q) : num x p+num y q≤2*r+1 := by
  have e:=corner hx hp pq h
  have u:=(ceil_spec hx hp).2.1
  have v:=(ceil_spec hy (show 1≤q by omega)).2.1
  by_cases k : 2*r+2≤num x p+num y q
  · have z:=Int.mul_le_mul_of_nonneg_right (show 2*r+1-num x p≤num y q-1 by omega)
      (show 0≤q by omega)
    grind
  omega

theorem beside (hx : 1≤x) (hp : 1≤p) (hy : 1≤y) (pq : p≤q)
    (h : fits r x y p q) : Birch.Edge r ⟨x,p,num x p⟩ ⟨y,q,num y q⟩ := by
  have c:=advance hx hp hy pq h
  have l:=corner hx hp pq h
  have u:=(ceil_spec hx hp).2.2.1
  have v:=(ceil_spec hy (show 1≤q by omega)).2.2.1
  have z:=Int.mul_nonneg (show 0≤2*r+1-num x p-num y q by omega)
      (show 0≤q-p by omega)
  refine ⟨c,?_,?_⟩
  · simp only [Birch.alone,Large.tax];omega
  simp only [Birch.alone,Large.tax]
  by_cases f : num x p+num y q≤2*r
  · have g:=Int.mul_le_mul_of_nonneg_right (show num x p≤2*r-num y q by omega)
      (show 0≤p by omega);omega
  have z₁ : num x p+num y q=2*r+1 := by omega
  have w : num y q*q+(2*r-num y q)*p=num x p*p+(2*r-num x p)*q+(q-p) := by
    rw [show num y q=2*r-num x p+1 by omega];grind
  have z₂ : x+y≤num y q*q+(2*r-num y q)*p := by rw [w];omega
  omega

end E612.Fir
