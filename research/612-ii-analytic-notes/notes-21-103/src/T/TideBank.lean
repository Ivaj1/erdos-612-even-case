import TideLocal
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def pc (b x : Int) := b*b-max 0 (b-4*x)*max 0 (b-4*x)
def wallet (n x : Int) := 3600*pc (1*n) x+
    625*pc (3*n) x+
    400*pc (6*n) x+
    280*pc (9*n) x+
    216*pc (13*n) x+
    154*pc (18*n) x+
    350*pc (24*n) x
theorem portion (h : y≤x) (b : Int) :
    8*(x-y)*max 0 (b-4*x)≤pc b x-pc b y := by
  unfold pc
  by_cases u : b≤4*x
  · rw [Int.max_eq_left (show b-4*x≤0 by omega)]
    have :=sqI (max 0 (b-4*y));grind
  rw [Int.max_eq_right (show 0≤b-4*x by omega),Int.max_eq_right (show 0≤b-4*y by omega)]
  have :=sqI (x-y);grind

theorem pieceBound (h : 0≤x) (t : 0≤b) : 0≤pc b x ∧ pc b x≤b*b := by
  have a:=Int.mul_nonneg (show 0≤b-max 0 (b-4*x) by omega) (show 0≤b+max 0 (b-4*x) by omega)
  have :=sqI (max 0 (b-4*x))
  unfold pc;grind

theorem rangeF (hn : 0<n) (hx : 0≤x) : 0≤wallet n x ∧ wallet n x≤334305*n*n := by
  have :=pieceBound hx (by omega : 0≤1*n)
  have :=pieceBound hx (by omega : 0≤3*n)
  have :=pieceBound hx (by omega : 0≤6*n)
  have :=pieceBound hx (by omega : 0≤9*n)
  have :=pieceBound hx (by omega : 0≤13*n)
  have :=pieceBound hx (by omega : 0≤18*n)
  have :=pieceBound hx (by omega : 0≤24*n)
  unfold wallet;grind

theorem upperF (h : y≤x) : 8*(x-y)*rate n x≤wallet n x-wallet n y := by
  have :=portion h (1*n)
  have :=portion h (3*n)
  have :=portion h (6*n)
  have :=portion h (9*n)
  have :=portion h (13*n)
  have :=portion h (18*n)
  have :=portion h (24*n)
  unfold wallet rate;grind

theorem asc (h : y≤x) (n : Int) : wallet n y≤wallet n x := by
  have :=upperF (n:=n) h
  have :=Int.mul_nonneg (show 0≤8*(x-y) by omega) (posRate n x)
  omega

theorem decr (h : y≤x) (n : Int) : rate n x≤rate n y := by
  unfold rate;omega

theorem fraction (n : Int) (e : y≤x) (g : y≤z) (h : 0≤k) (hv : k≤v)
    (w : (z-y)*k≤(x-y)*v) : 8*k*((z-y)*rate n z)≤v*(wallet n x-wallet n y) := by
  have t:=posRate n z
  by_cases a : x≤z
  · have :=Int.mul_le_mul_of_nonneg_right w t
    have :=Int.mul_le_mul_of_nonneg_left (decr a n)
      (Int.mul_nonneg (show 0≤x-y by omega) (show 0≤v by omega))
    have :=Int.mul_le_mul_of_nonneg_left (upperF (n:=n) e) (show 0≤v by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_left (upperF (n:=n) g) h
  have :=Int.mul_le_mul_of_nonneg_right hv (show 0≤wallet n z-wallet n y by have :=asc g n;omega)
  have :=Int.mul_le_mul_of_nonneg_left (asc (show z≤x by omega) n) (show 0≤v by omega)
  grind
end E612.Tide
