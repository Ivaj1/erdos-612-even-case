import LoomGate
namespace E612.Loom
open E612.Large
set_option maxHeartbeats 2800000
variable {r t s f n i j k l b : Int} {H X Y J Z U V : Pt}

variable {d a e p q x y g z : Int}

def Fits (r d a e g x z k j : Int) : Prop :=
  let q:=x+g-z
  let p:=q+a-e
  let y:=d+q-e-x
  1≤p ∧ 1≤q ∧ 1≤y ∧ 1≤z ∧ x≤k*p ∧ y≤j*q ∧
  (k+j≤2*r ∨ d-e≤(2*r-1)*q+(k-1)*(a-e)+min 0 (a-e))

theorem smaller (hr : 1≤r) (hk : 1≤k) (hj : 1≤j) (v : Fits r d a e g x z k j)
    (lo : 1≤s) (hi : s≤z) : Fits r d a e g x s k j := by
  unfold Fits at *
  dsimp only at *
  have := Int.mul_nonneg (show 0≤k by omega) (show 0≤z-s by omega)
  have := Int.mul_nonneg (show 0≤j-1 by omega) (show 0≤z-s by omega)
  have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤z-s by omega)
  grind

theorem larger (hr : 1≤r) (hk : 1≤k) (hj : 1≤j) (v : Fits r d a e g x z k j)
    (lo : x≤s) : Fits r d a e g s z k j := by
  unfold Fits at *
  dsimp only at *
  have := Int.mul_nonneg (show 0≤k-1 by omega) (show 0≤s-x by omega)
  have := Int.mul_nonneg (show 0≤j by omega) (show 0≤s-x by omega)
  have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤s-x by omega)
  grind

theorem useFit (h : Good r t H) (x0 : Good r t X) (y0 : Good r t Y) (j0 : Good r t J)
    (a0 : H.k+k≤2*r) (b0 : k+j≤2*r+1) (c0 : J.k+j≤2*r)
    (e0 : H.a+X.a+Y.a=t*(3*r-1)+X.u) (f : X.a+Y.a+J.a=t*(3*r-1)+Y.u)
    (m : Fits r (t*(3*r-1)) H.a J.a J.u X.a Z.a k j)
    (endpt : Check r t Y J Z) : Path r t H X J Z (J.u-t) := by
  have := endpt.2.1
  unfold Fits at m
  dsimp only at m
  rw [show X.a+J.u-Z.a=Y.u by omega, show Y.u+H.a-J.a=X.u by omega,
      show t*(3*r-1)+Y.u-J.a-X.a=Y.a by omega] at m
  have kx : X.k≤k := by
    by_cases q : X.k≤k
    · exact q
    have := Int.mul_le_mul_of_nonneg_right (show k≤X.k-1 by omega) (show 0≤X.u by omega)
    have := x0.2.2.2.2.2.1
    omega
  have jy : Y.k≤j := by
    by_cases q : Y.k≤j
    · exact q
    have := Int.mul_le_mul_of_nonneg_right (show j≤Y.k-1 by omega) (show 0≤Y.u by omega)
    have := y0.2.2.2.2.2.1
    omega
  exact span h x0 y0 j0 kx jy a0 b0 c0 e0 f m.2.2.2.2.2.2 endpt

end E612.Loom
