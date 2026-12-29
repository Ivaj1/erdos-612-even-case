import TideRate
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem sqI (u : Int) : 0≤u*u := by
  by_cases h : 0≤u
  · exact Int.mul_nonneg h h
  have :=Int.mul_nonneg (show 0≤-u by omega) (show 0≤-u by omega)
  grind

theorem raised (hn : 0<n) (hx : 0≤x) (hd : 0<d)
    (b : 16*d*x≤p*u*n) :
    (96*d-p*u)*(52500*n)≤5*(48*d+p*u)*rate n x := by
  have :=Int.mul_le_mul_of_nonneg_left (fifteen hn hx) (show 0≤16*d by omega)
  have :=Int.mul_le_mul_of_nonneg_right b (show 0≤5*rate n x+52500*n by have :=posRate n x;omega)
  apply Int.le_of_mul_le_mul_left _ hn
  grind

theorem join {a b C : Int} (hp : 0<p) (hw : 0<w) (hd : 0<d) (hu : 48≤u)
    (hc : 0≤C)
    (l : (96*d-p*u)*C≤5*(48*d+p*u)*a)
    (r : (96*d-w*u)*C≤5*(48*d+w*u)*b) :
    (2*d+p+w)*(192*d-(p+w)*u)*C≤
       5*(96*d+(p+w)*u)*((d+p)*a+(d+w)*b) := by
  have pp :=Int.mul_pos hp (show 0<u by omega)
  have pw :=Int.mul_pos hw (show 0<u by omega)
  have pl : 0<48*d+p*u := by omega
  have pr : 0<48*d+w*u := by omega
  have s : 0≤96*d+(p+w)*u := by grind
  have i:=Int.mul_le_mul_of_nonneg_left l
    (Int.mul_nonneg s (Int.mul_nonneg (show 0≤d+p by omega) (show 0≤48*d+w*u by omega)))
  have j:=Int.mul_le_mul_of_nonneg_left r
    (Int.mul_nonneg s (Int.mul_nonneg (show 0≤d+w by omega) (show 0≤48*d+p*u by omega)))
  have z:=Int.mul_nonneg
      (Int.mul_nonneg (sqI d) (sqI (p-w)))
      (Int.mul_nonneg hc (Int.mul_nonneg (show 0≤u by omega) (show 0≤u-48 by omega)))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pl pr)
  grind

theorem discr (lo : 16≤q) (hi : q≤24) :
    0≤66*d*d+(1629-165*q)*d+99*q*q-1341*q := by
  have :=sqI (132*d+1629-165*q)
  have :=Int.mul_nonneg (show 0≤q-16 by omega) (show 0≤20394-121*(q+16) by omega)
  grind

theorem total (hp : 0<p) (hw : 0<w) (hd : 0<d) (hq : q=d+p+w)
    (lo : 15≤q) (hi : q≤24) (hu : u=33*q-447)
    (hc : 0≤C)
    (l : (96*d-p*u)*C≤5*(48*d+p*u)*a)
    (r : (96*d-w*u)*C≤5*(48*d+w*u)*b) :
    (27-p-q-w)*C≤(q-w)*a+(q-p)*b := by
  have i:=join hp hw hd (by omega : 48≤u) hc l r
  have k : 0≤(q-15)*(66*d*d+(1629-165*q)*d+99*q*q-1341*q) := by
    by_cases h : q=15
    · simp [h]
    exact Int.mul_nonneg (by omega) (discr (by omega) hi)
  have f : 5*(96*d+(p+w)*u)*(27-p-q-w)≤(2*d+p+w)*(192*d-(p+w)*u) := by
    subst u;subst q;grind
  have := Int.mul_le_mul_of_nonneg_right f hc
  have := Int.mul_pos (show 0<p+w by omega) (show 0<u by omega)
  apply Int.le_of_mul_le_mul_left _ (show 0<5*(96*d+(p+w)*u) by omega)
  subst q;grind
end E612.Tide
