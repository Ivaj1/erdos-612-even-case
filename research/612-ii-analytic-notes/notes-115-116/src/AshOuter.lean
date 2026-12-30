import AshTight
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {s w a : Int}
theorem slope (hr : 2≤r) (e : 4*t-4≤3*r) (hw : 1≤w)
    (v : p+w≤2*t-1) (hp : 1≤p) :
    4*r*(2*t-1)+2*r*max 0 (2*(p+w)-(2*t-1))+2*(4*t-5-p) < 4*(t*(3*r-1)+w) := by
  have f : 2*r*max 0 (2*(p+w)-(2*t-1)) ≤ 2*r*(2*t-1)-2*(2*t-1-(p+w)) := by
    have :=Int.mul_nonneg (show 0≤r-1 by omega)
      (show 0≤2*t-1-max 0 (2*(p+w)-(2*t-1)) by omega)
    have l : max 0 (2*(p+w)-(2*t-1)) ≤ p+w := by omega
    grind
  grind

theorem margin (hr : 2≤r) (e : 4*t-4≤3*r)
    (hx : 1≤x) (hy : 1≤y) (hp : 1≤p) (hw : 1≤w) (hq : 1≤q) (hs : 1≤s)
    (j : w≤p) (v : p+w≤2*t-1) (a : p+x-y<2*q)
    (f : x*w+y*p≤2*r*p*w)
    (u : (t*(3*r-1)+p-x-y)*p+x*q≤2*r*q*p)
    (z : (t*(3*r-1)+w-x-y)*w+y*s≤2*r*s*w) : 2*t≤q+s := by
  by_cases l : q+s≤2*t-1
  · have h:=Int.mul_le_mul_of_nonneg_right j (show 0≤p by omega)
    have b:=harmonic (m:=t*(3*r-1)+w-x-y) hp hw hq hs f hr (by grind) z l
    have g:=widthSum hp hw hy j (show x-y≤4*t-5-p by omega) (by omega)
    have m:=Int.mul_lt_mul_of_pos_right (slope hr e hw v hp)
      (Int.mul_pos (show 0<p by omega) (show 0<w by omega))
    have i : 0≤x*w+y*p := Int.add_nonneg (Int.mul_nonneg (by omega) (by omega))
        (Int.mul_nonneg (by omega) (by omega))
    let k:=2*(p+w)-(2*t-1)
    have y0:=Int.mul_le_mul_of_nonneg_right (show k≤max 0 k by omega) i
    have z0:=Int.mul_le_mul_of_nonneg_left f (show 0≤max 0 k by omega)
    unfold k at *
    grind
  omega

theorem ordered (hr : 2≤r) (e : 4*t-4≤3*r) (a : Check r t A X Y) (b : Check r t X Y B)
    (u : Check r t X A U) (v : Check r t Y B V) (j : Y.u≤X.u)
    (n : X.u+Y.u<2*t) (f : ¬fits r t A X) : 2*t≤A.u+B.u := by
  have h:=pair u.rev a
  have k:=pair v.rev b.rev
  have c : A.a=t*(3*r-1)+X.u-X.a-Y.a := by have :=a.2.1;omega
  have d : B.a=t*(3*r-1)+Y.u-X.a-Y.a := by have :=b.2.1;omega
  rw [c] at h;rw [d] at k
  exact margin hr e a.1.1 b.1.1 a.1.2.2.1 b.1.2.2.1 u.1.2.2.1 v.1.2.2.1 j
    (by omega) (small a u f) (pair a b) h k

theorem flanks (hr : 2≤r) (e : 4*t-4≤3*r) (a : Check r t A X Y) (b : Check r t X Y B)
    (u : Check r t X A U) (v : Check r t Y B V)
    (n : X.u+Y.u<2*t) (f : ¬fits r t A X) (g : ¬fits r t B Y) : 2*t≤A.u+B.u := by
  rcases Int.le_total Y.u X.u with j|j
  · exact ordered hr e a b u v j n f
  have :=ordered hr e b.rev a.rev v u j (by omega) g;omega
end E612.Ash
