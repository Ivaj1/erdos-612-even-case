import Planar
/-!
The finite tester obtains a nonnegative separating combination
whenever a triangle cannot support a control with a bad slope.
-/
namespace E612.Planar
set_option maxHeartbeats 2800000

theorem noOverlap (u v a b c f g h i j k : Rat)
    (hu : 0≤u) (hv : 0≤v) (hp : 0<u+v)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hf : u*f+v*i≤0) (hg : u*g+v*j≤0) (hh : u*h+v*k≤0)
    (x : 0<a*f+b*g+c*h) (y : 0<a*i+b*j+c*k) : False := by
  have := Rat.mul_le_mul_of_nonneg_left hf ha
  have := Rat.mul_le_mul_of_nonneg_left hg hb
  have := Rat.mul_le_mul_of_nonneg_left hh hc
  have := Rat.mul_nonneg hu (Rat.le_of_lt x)
  have := Rat.mul_nonneg hv (Rat.le_of_lt y)
  by_cases z : 0<u
  · have := Rat.mul_pos z x
    grind
  have := Rat.mul_pos (show 0<v by grind) y
  grind

theorem chord (P Q A B c m a b t d D z Z : Rat)
    (ht : 0≤t) (hd : D=d-(a+b)*t) (hz : Z=z+b*t)
    (ha : A=P*d+Q*z+c) (hb : B=P*D+Q*Z+c)
    (h : 0≤P*a+(P-Q)*b+m) : B-A≤t*m := by
  subst A B D Z
  have := Rat.mul_nonneg ht h
  grind

-- The mirror step traverses the mirrored subsegment backwards.
theorem mirror (A B l c : Rat) (h : B-A≤l*c) : (-A)-(-B)≤l*c := by grind

theorem interpolate (x y t a b : Rat) (hx : 0<x) (hy : 0<y)
    (ht : 0≤t) (ht' : t≤1) (u : a=(1-t)*x) (v : b=t*y) :
    0<a+b := by
  have := Rat.mul_nonneg (show 0≤1-t by grind) (Rat.le_of_lt hx)
  have := Rat.mul_nonneg ht (Rat.le_of_lt hy)
  by_cases z : 0<t
  · have := Rat.mul_pos z hy
    grind
  have := Rat.mul_pos (show 0<1-t by grind) hx
  grind

theorem subsegments (r p q w : Int) (X Y : Rat)
    (h : Chain (p+q+w-27+(9-(q:Rat))/r) X Y 1)
    (hr : 1≤r) :
    (r:Rat)*(Y-X)≤(Seams.cost r p q w:Rat) := by
  have := addChain h
  have t : 0<(r:Rat) := by
    have := Rat.intCast_le_intCast.mpr hr
    grind
  have k := Rat.div_mul_cancel (a:=9-(q:Rat)) (b:=(r:Rat)) (by grind)
  have := Rat.mul_le_mul_of_nonneg_left (addChain h) (Rat.le_of_lt t)
  unfold Seams.cost
  grind
end E612.Planar
