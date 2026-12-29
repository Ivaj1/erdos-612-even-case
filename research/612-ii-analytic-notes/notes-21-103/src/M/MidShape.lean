import MidNo
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


variable {P F : Price} {C D a b c d e m : Int}

theorem sumShape (l : radialConvex r P) (u : radialConvex r F) :
    radialConvex r (fun x y => P x y+F x y) := by
  intro A B C D i j k h s x y
  have := l i j k h s x y; have := u i j k h s x y
  unfold skew at *;grind

theorem cubicShape (a b c d : Int) (hd : 0≤d) :
    radialConvex r (price (poly a b c d)) := by
  intro A B C D i j k h s x y
  have := Int.mul_nonneg hd (Int.mul_nonneg (show 0≤A-B by omega)
    (Int.mul_nonneg (show 0≤C-D by omega) (Int.mul_nonneg (show 0≤C-D-(A-B) by omega)
      (show 0≤C-D+(A-B) by omega))))
  have hC : C=A+B-D := by omega
  subst C
  unfold skew price poly
  grind

def sqp (x : Int) := (max 0 x)*(max 0 x)

theorem effect (x t : Int) (ht : 0≤t) :
    sqp (x+t)-sqp (x-t)=4*t*max 0 x+sqp (t-max x (-x)) := by
  unfold sqp
  by_cases a : 0≤x
  · rw [show max 0 (x+t)=x+t by omega,show max 0 x=x by omega,show max x (-x)=x by omega]
    by_cases b : t≤x
    · rw [show max 0 (x-t)=x-t by omega,show max 0 (t-x)=0 by omega];grind
    rw [show max 0 (x-t)=0 by omega,show max 0 (t-x)=t-x by omega];grind
  rw [show max 0 (x-t)=0 by omega,show max 0 x=0 by omega,show max x (-x)= -x by omega]
  rw [show t- -x=x+t by omega];grind

theorem sqpMono (hn : 0<n) (hm : n≤m) (ha : 0≤a) (hb : 0≤b) :
    m*sqp (a*n-b)≤n*sqp (a*m-b) := by
  unfold sqp
  have f := Int.mul_le_mul_of_nonneg_left hm ha
  by_cases h : a*n≤b
  · rw [show max 0 (a*n-b)=0 by omega]
    have := Int.mul_nonneg (show 0≤n by omega) (sq (max 0 (a*m-b)));grind
  rw [show max 0 (a*n-b)=a*n-b by omega,show max 0 (a*m-b)=a*m-b by omega]
  have lo : b*b≤a*n*(a*m) := Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (show b≤a*m by omega) hb) (Int.mul_le_mul_of_nonneg_right
      (show b≤a*n by omega) (show 0≤a*m by omega))
  have := Int.mul_nonneg (show 0≤m-n by omega) (show 0≤a*n*(a*m)-b*b by omega)
  grind

theorem effMono (hn : 0<n) (hm : n≤m) (ha : 0≤a) (x : Int) :
    m*(sqp (x+a*n)-sqp (x-a*n)) ≤ n*(sqp (x+a*m)-sqp (x-a*m)) := by
  rw [effect x _ (Int.mul_nonneg ha (show 0≤n by omega)),
    effect x _ (Int.mul_nonneg ha (show 0≤m by omega))]
  have := sqpMono hn hm ha (show 0≤max x (-x) by omega)
  grind

theorem hingeShape (a b c e : Int) (he : 0≤e) (h : 0≤a+b) :
    radialConvex r (price (spline a b c e)) := by
  intro A B C D i j k f s x y
  have q := effMono (show 0<A-B by omega) f (show 0≤3*(a+b) by omega)
    ((a-b)*(3*(A+B)-9)+c)
  have t := Int.mul_le_mul_of_nonneg_left q he
  have hC : C=A+B-D := by omega
  subst C
  unfold skew price spline bend
  unfold sqp at t
  grind

end E612.Mid
