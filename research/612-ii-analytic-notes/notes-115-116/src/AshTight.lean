import AshGlobal
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem small (h : Check r t A X Y) (v : Check r t X A Z) (u : ¬fits r t A X) :
    X.u+X.a-Y.a<2*A.u := by
  have q:=v.1.2.2.1;have e:=v.2.1;have a:=h.2.1
  by_cases i : 2*A.u≤X.u+X.a-Y.a
  · have s : Large.tax r X A + X.a≤X.k*X.u := by have :=h.2.2;unfold Large.tax at *;omega
    have f:=Int.mul_le_mul_of_nonneg_left (show 2*A.u≤A.u+(X.a-Z.a) by omega)
        (show 0≤A.k by have :=v.1.2.2.2.1;omega)
    have n : 0≤Large.tax r A Z := Int.le_max_left _ _
    have :=v.2.2;have :=v.1.1
    rw [Int.mul_left_comm] at f
    exact False.elim (u (drop h.1 v s (by omega) (by omega)))
  omega

variable {s w m a : Int}
theorem harmonic (hp : 1≤p) (hw : 1≤w) (hq : 1≤q) (hs : 1≤s)
    (f : x*w+y*p≤2*r*p*w) (hr : 2≤r)
    (u : m*p+x*q≤2*r*q*p) (v : m*w+y*s≤2*r*s*w)
    (l : q+s≤2*t-1) :
    4*m*p*w≤(4*r*p*w-(x*w+y*p))*(2*t-1) := by
  let k:=4*r*p*w-(x*w+y*p)
  have j : 0≤k := by
    have :=Int.mul_nonneg (Int.mul_nonneg (show 0≤r by omega) (show 0≤p by omega)) (show 0≤w by omega)
    unfold k;grind
  have e : m*p*w*(q+s)≤k*q*s := by
    have :=Int.mul_le_mul_of_nonneg_right u (Int.mul_nonneg (show 0≤w by omega) (show 0≤s by omega))
    have :=Int.mul_le_mul_of_nonneg_right v (Int.mul_nonneg (show 0≤p by omega) (show 0≤q by omega))
    unfold k;grind
  have b : 4*m*p*w≤k*(q+s) := by
    by_cases a : k*(q+s)<4*m*p*w
    · have :=Int.mul_lt_mul_of_pos_right a (show 0<q+s by omega)
      have :=Int.mul_nonneg j (sq (q-s))
      grind
    omega
  exact Int.le_trans b (Int.mul_le_mul_of_nonneg_left l j)

theorem widthSum (hp : 1≤p) (hw : 1≤w) (hy : 1≤y) (e : w≤p)
    (g : x-y≤a) (ha : 0≤a) :
    2*(x+y)*p*w≤(p+w)*(x*w+y*p)+a*p*w := by
  have k : x*w-y*p≤a*w := by
    have :=Int.mul_le_mul_of_nonneg_left e (show 0≤y by omega)
    have :=Int.mul_le_mul_of_nonneg_right g (show 0≤w by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_left k (show 0≤p-w by omega)
  have :=Int.mul_nonneg ha (sq w)
  grind
end E612.Ash
