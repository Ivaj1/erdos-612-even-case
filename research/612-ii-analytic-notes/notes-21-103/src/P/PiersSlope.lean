import PiersShape
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

private theorem quad (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -x by omega);grind

theorem tangent {M W U : Int} (k : Int) (hq : 1≤q) (hw : 1≤w)
    (hz : 1≤z) (endpt : q*z≤w*(2*r*q-y)) (dc : (72*r-M)*(72*r-M)≤144*(W-2*U)) :
    2*U*q*(w-1)+min 0 ((2*r*M-k*k)*q+(12*k-M-72*r)*y) ≤
      W*q*(w-1)+(M*q-36*y)*z := by
  let t := (2*r*M-k*k)*q+(12*k-M-72*r)*y
  let b := (M*q-36*y)*(2*r*q-y)
  have e := Int.mul_nonneg (show 0≤w-1 by omega) (show 0≤q by omega)
  have a : q*t≤b := by
    have := quad (k*q-6*y)
    unfold b t;grind
  have c : 0≤(W-2*U)*q*q+b := by
    have := Int.mul_le_mul_of_nonneg_right dc (quad q)
    have := quad (72*y-(72*r+M)*q)
    unfold b;grind
  have := Int.mul_nonneg (show 0≤w-1 by omega) c
  by_cases h : M*q-36*y≤0
  · have j := Int.mul_le_mul_of_nonneg_left endpt (show 0≤36*y-M*q by omega)
    have a0 : 2*U*q*(w-1)+t ≤ W*q*(w-1)+(M*q-36*y)*z := by
      apply Int.le_of_mul_le_mul_left (a:=q) _ hq
      unfold b at *;grind
    unfold t at a0;omega
  have := Int.mul_nonneg (show 0≤M*q-36*y by omega) (show 0≤z by omega)
  have := Int.mul_le_mul_of_nonneg_right (show 2*U≤W by
    have := quad (72*r-M);omega) e
  grind

def margin (r p q w y z : Int) : Int :=
  (p+3*q-36)*r*r*q+12*r*q+(18*r-6)*y-(2*r+1)*q*y+4*w*r*(r+1)*q-(3*y+4*q)*z

def fine (r p q w y z : Int) : Int :=
  264 * margin r p q w y z - 4*(r+1)*q*edgeLine r (18*r-6+w-y-z) z

def minor (r M O T U A S k p q w y : Int) : Int :=
  U*q*(p+3*(w-1))+A*q*q+S*q+(O-T*q)*y+
     min 0 ((2*r*M-k*k)*q+(12*k-M-72*r)*y)

theorem project3 (s : Window 3 L x y z R p q w) :
    22 * minor 3 80 576 148 108 324 (-1088) 23 p q w y ≤ fine 3 p q w y z := by
  have vz := s.last
  have u := tangent (W:=532) (M:=80) (U:=108) (r:=3) (z:=z) (y:=y)
    23 s.hq s.hw s.hz (by grind) (by decide)
  unfold fine minor margin
  simp [edgeLine]
  grind

theorem project4 (s : Window 4 L x y z R p q w) :
    22 * minor 4 192 792 188 192 576 (-2736) 31 p q w y ≤ fine 4 p q w y z := by
  have vz := s.last
  have u := tangent (W:=848) (M:=192) (U:=192) (r:=4) (z:=z) (y:=y)
    31 s.hq s.hw s.hz (by grind) (by decide)
  unfold fine minor margin
  simp [edgeLine]
  grind

theorem project5 (s : Window 5 L x y z R p q w) :
    22 * minor 5 168 1008 204 300 900 (-5928) 38 p q w y ≤ fine 5 p q w y z := by
  have vz := s.last
  have u := tangent (W:=1212) (M:=168) (U:=300) (r:=5) (z:=z) (y:=y)
    38 s.hq s.hw s.hz (by grind) (by decide)
  unfold fine minor margin
  simp [edgeLine]
  grind

end E612.Piers
