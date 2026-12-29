import LoomPath
namespace E612.Loom
open E612.Large
set_option maxHeartbeats 2800000
variable {r t s f n i j k l b : Int} {H X Y J Z U V : Pt}

theorem arm (h : Good r t H) (x : Good r t X) (y : Good r t Y)
    (u : X.k≤k) (v : Y.k≤j) (a : H.k+k≤2*r) (b : k+j≤2*r+1)
    (e : H.a+X.a+Y.a=t*(3*r-1)+X.u)
    (z : X.a≤k*X.u) (l : X.a+Y.a≤k*X.u+(2*r-k)*Y.u) :
    Check r t H X Y := by
  apply less x u h y (by omega) (by omega) e
  have g:=h.2.2.2.2.2.2
  have :=Int.mul_le_mul_of_nonneg_right (show H.k ≤ 2*r-k by omega)
    (show 0≤H.u by have := h.2.2.1;omega)
  omega

theorem span (h : Good r t H) (x : Good r t X) (y : Good r t Y) (j0 : Good r t J)
    (u : X.k≤k) (v : Y.k≤j) (a : H.k+k≤2*r) (b : k+j≤2*r+1) (c : J.k+j≤2*r)
    (e : H.a+X.a+Y.a=t*(3*r-1)+X.u) (f : X.a+Y.a+J.a=t*(3*r-1)+Y.u)
    (b0 : k+j≤2*r ∨ t*(3*r-1)-J.a ≤ (2*r-1)*Y.u+(k-1)*(H.a-J.a)+min 0 (H.a-J.a))
    (endpt : Check r t Y J Z) : Path r t H X J Z (J.u-t) := by
  apply three _ _ endpt
  · rcases b0 with w|w
    · exact exactEdge x h y (by omega) (by omega) e
    have :=x.2.2.2.2.2.2
    have p:= Int.mul_le_mul_of_nonneg_right u (show 0≤X.u by have := x.2.2.1;omega)
    apply arm h x y u v a b e (by omega)
    have aux := congrArg (fun z => k*z) (show X.u=Y.u+(H.a-J.a) by omega)
    have : min 0 (H.a-J.a) ≤ H.a-J.a := by omega
    grind
  · rcases b0 with w|w
    · exact exactEdge y x j0 (by omega) (by omega) f
    by_cases q : k+j≤2*r
    · exact exactEdge y x j0 (by omega) (by omega) f
    have :=y.2.2.2.2.2.2
    have p:= Int.mul_le_mul_of_nonneg_right v (show 0≤Y.u by have := y.2.2.1;omega)
    apply Check.rev
    apply arm j0 y x v u c (by omega) (by omega) (by omega)
    have aux := congrArg (fun z => (k-1)*z) (show X.u=Y.u+(H.a-J.a) by omega)
    have eq : j=2*r+1-k := by omega
    rw [eq]
    have : min 0 (H.a-J.a) ≤ 0 := by omega
    grind

theorem cap (h : Good r t H) (x : Good r t X) (y : Good r t Y) (j0 : Good r t J)
    (o : Good r t U) (l : X.k≤k) (m : Y.k≤k) (n0 : U.k≤j)
    (a : H.k+k≤2*r) (b : k+j≤2*r+1) (c : J.k+k≤2*r)
    (e : H.a+X.a+U.a=t*(3*r-1)+X.u)
    (f : X.a+U.a+Y.a=t*(3*r-1)+U.u)
    (g : U.a+Y.a+J.a=t*(3*r-1)+Y.u)
    (p : X.a+U.a≤k*X.u+(2*r-k)*U.u)
    (q : Y.a+U.a≤k*Y.u+(2*r-k)*U.u)
    (z : U.a+max 0 (X.a-(2*r-j)*X.u)+max 0 (Y.a-(2*r-j)*Y.u)≤j*U.u)
    (endpt : Check r t Y J Z) (u : U.a=t*(3*r-1)-s) :
    Path r t H X J Z ((2*r-2)*t-s+J.u) := by
  have :=x.2.2.2.2.2.2; have :=y.2.2.2.2.2.2
  have := Int.mul_le_mul_of_nonneg_right l (show 0≤X.u by have := x.2.2.1;omega)
  have := Int.mul_le_mul_of_nonneg_right m (show 0≤Y.u by have := y.2.2.1;omega)
  exact four (arm h x o l n0 a b e (by omega) p)
    (less o n0 x y (by omega) (by omega) f z)
    (arm j0 y o m n0 c b (by omega) (by omega) q).rev endpt u
end E612.Loom
