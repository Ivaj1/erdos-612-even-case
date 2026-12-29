import QuoinTest
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

structure Rise (r t : Int) (X J : Pt) : Prop where
  old : Good r t X
  fresh : Good r t J
  size : X.a≤J.a
  up : J.a-X.a≤J.u-X.u
  down : J.k≤X.k

theorem raisePoint (h : Good r t X) (a : X.a≤x) (b : width r t x)
    (c : x-X.a≤p-X.u) : ∃ J, Rise r t X J ∧ J.a=x ∧ J.u=p := by
  have hp : 1≤p :=by have :=h.2.2.1;omega
  have j:=ceil_spec b.1 hp
  have u:=h.2.2.2.1
  have :=Int.mul_nonneg (show 0≤X.k-1 by omega) (show 0≤p-X.u by omega)
  have l : x≤X.k*p := by have :=h.2.2.2.2.2.2;grind
  have e : num x p≤X.k := by
    by_cases s : X.k<num x p
    · have :=Int.mul_le_mul_of_nonneg_right (show X.k≤num x p-1 by omega)
         (show 0≤p by omega);omega
    omega
  exact ⟨_,⟨h,basic b.1 hp b.2 (by have :=h.2.2.2.2.1;omega),a,c,e⟩,rfl,rfl⟩

theorem spare (u : Check r t A X Y) (g : Good r t Y)
    (v : 2*r+2≤X.k+Y.k) : Y.u<X.u := by
  have :=g.2.2.2.2.2.1
  have :=u.1.2.2.2.2.2.1
  have :=Int.mul_nonneg (show 0≤X.k+Y.k-2*r-2 by omega)
      (show 0≤Y.u by have :=g.2.2.1;omega)
  have f : X.a+(Y.a-(2*r-X.k)*Y.u)≤X.k*X.u := by
    have :=u.2.2;unfold Large.tax at *;omega
  grind

theorem together (u : Check r t A X Y) (v : Check r t X Y B) : X.k+Y.k≤2*r+1 := by
  by_cases a : 2*r+2≤X.k+Y.k
  · have :=spare u v.1 a;have :=spare v.rev u.1 (by omega);omega
  omega

theorem cheaper (u : Rise r t X J) (v : Rise r t Y K) :
    Large.tax r J K≤Large.tax r X Y+(K.a-Y.a) := by
  have :=u.down;have :=u.old.2.2.2.2.1;have :=v.up;have :=v.size
  have :=Int.mul_nonneg (show 0≤2*r-X.k by omega) (show 0≤K.u-Y.u by omega)
  have :=Int.mul_nonneg (show 0≤X.k-J.k by omega)
    (show 0≤K.u by have :=v.fresh.2.2.1;omega)
  have g : (2*r-X.k)*Y.u≤(2*r-J.k)*K.u :=by grind
  unfold Large.tax;omega

theorem contact (u : Rise r t X J) (l : Rise r t A H) (m : Rise r t Y K)
    (e : Check r t A X Y) (ll : A.k+X.k≤2*r+1) (rr : X.k+Y.k≤2*r+1)
    (n : H.a+J.a+K.a=t*(3*r-1)+J.u) : Check r t H J K := by
  have :=l.down;have :=m.down;have :=u.down
  by_cases a : J.k<X.k
  · exact exactEdge u.fresh l.fresh m.fresh (by omega) (by omega) n
  have j : J.k=X.k:=by omega
  have :=cheaper u l;have :=cheaper u m
  have :=e.2.2;have :=e.2.1
  have :=u.up;have :=u.size
  have :=Int.mul_nonneg (show 0≤X.k-1 by have :=u.old.2.2.2.1;omega) (show 0≤J.u-X.u by omega)
  refine ⟨u.fresh,n,?_⟩
  grind
end E612.Beach
