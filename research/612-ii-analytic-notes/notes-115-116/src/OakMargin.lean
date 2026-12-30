import OakLast
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {s w m a : Int}
theorem harmonicFull (hp : 1≤p) (hw : 1≤w) (hq : 1≤q) (hs : 1≤s)
    (f : x*w+y*p≤2*r*p*w) (hr : 2≤r)
    (u : m*p+x*q≤2*r*q*p) (v : m*w+y*s≤2*r*s*w)
    (l : q+s≤2*t) :
    4*m*p*w≤(4*r*p*w-(x*w+y*p))*(2*t) := by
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

theorem shorter (hr : t≤r) (hp : 1≤p) (hw : 1≤w) (v : p+w≤2*t-2) :
    4*r*(2*t)+2*r*max 0 (2*(p+w)-2*t)+2*(4*t-3-p) < 4*(t*(3*r-1)+w) := by
  have j : 2*r*max 0 (2*(p+w)-2*t) ≤ 2*r*(2*t-4)-2*(2*t-2-p-w) := by
    have :=Int.mul_nonneg (show 0≤r-1 by omega)
      (show 0≤2*t-4-max 0 (2*(p+w)-2*t) by omega)
    have l : max 0 (2*(p+w)-2*t) ≤ p+w-2 := by omega
    grind
  grind

theorem extraMargin (hr : 2≤r) (e : t≤r)
    (hx : 1≤x) (hy : 1≤y) (hp : 1≤p) (hw : 1≤w) (hq : 1≤q) (hs : 1≤s)
    (j : w≤p) (v : p+w≤2*t-1) (a : p+x-y<2*q)
    (f : x*w+y*p≤2*r*p*w)
    (u : (t*(3*r-1)+p-x-y)*p+x*q≤2*r*q*p)
    (z : (t*(3*r-1)+w-x-y)*w+y*s≤2*r*s*w) : 2*t<q+s := by
  by_cases l : q+s≤2*t
  · have h:=Int.mul_le_mul_of_nonneg_right j (show 0≤p by omega)
    have b:=harmonicFull (m:=t*(3*r-1)+w-x-y) hp hw hq hs f hr (by grind) z l
    have i0:=Int.mul_nonneg (show 0≤x by omega) (show 0≤w by omega)
    have i1:=Int.mul_nonneg (show 0≤y by omega) (show 0≤p by omega)
    have tp:=Int.mul_pos (show 0<p by omega) (show 0<w by omega)
    have d0:=(Int.mul_le_mul_of_nonneg_right (show x-y≤4*t-3-p by omega)
      (show 0≤p*w by omega))
    by_cases j0 : p+w=2*t-1
    · have y0:=strictEnd e hp hw j j0 tp i0 i1 (by grind) (by grind)
      have :=congrArg (fun k=>k*(x*w+y*p)) j0
      grind
    have g:=widthSum hp hw hy j (show x-y≤4*t-3-p by omega) (by omega)
    have m:=Int.mul_lt_mul_of_pos_right (shorter e hp hw (by omega)) tp
    have i : 0≤x*w+y*p := by omega
    let k:=2*(p+w)-2*t
    have y0:=Int.mul_le_mul_of_nonneg_right (show k≤max 0 k by omega) i
    have z0:=Int.mul_le_mul_of_nonneg_left f (show 0≤max 0 k by omega)
    unfold k at *
    grind
  omega

theorem orderStrong (hr : 2≤r) (e : t≤r) (a : Check r t A X Y) (b : Check r t X Y B)
    (u : Check r t X A U) (v : Check r t Y B V) (j : Y.u≤X.u)
    (n : X.u+Y.u<2*t) (f : ¬fits r t A X) : 2*t<A.u+B.u := by
  have h:=pair u.rev a
  have k:=pair v.rev b.rev
  have c : A.a=t*(3*r-1)+X.u-X.a-Y.a := by have :=a.2.1;omega
  have d : B.a=t*(3*r-1)+Y.u-X.a-Y.a := by have :=b.2.1;omega
  rw [c] at h;rw [d] at k
  exact extraMargin hr e a.1.1 b.1.1 a.1.2.2.1 b.1.2.2.1 u.1.2.2.1 v.1.2.2.1 j
    (by omega) (small a u f) (pair a b) h k

theorem stronger (hr : 2≤r) (e : t≤r) (a : Check r t A X Y) (b : Check r t X Y B)
    (u : Check r t X A U) (v : Check r t Y B V)
    (n : X.u+Y.u<2*t) (f : ¬fits r t A X) (g : ¬fits r t B Y) : 2*t<A.u+B.u := by
  rcases Int.le_total Y.u X.u with j|j
  · exact orderStrong hr e a b u v j n f
  have :=orderStrong hr e b.rev a.rev v u j (by omega) g;omega
end E612.Oak
