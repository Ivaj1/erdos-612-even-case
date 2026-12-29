import ShoreLow
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

theorem seven (hr : 16≤r) (hq : 14≤q) (hz : 1≤z) (u : z≤x) (g : z≤7*r) :
    fit r q z x 7 := by
  have b := bounds hz (by decide : (1:Int)≤7)
  have l := Int.mul_le_mul_of_nonneg_left (show cl z 7*7≤z+6 by omega) (show 0≤q-7 by omega)
  have := Int.mul_le_mul_of_nonneg_left g (show 0≤q-14 by omega)
  have := Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤7*r-13 by omega)
  unfold fit H;grind

theorem thirteen (hr : 16≤r) (hq : 15≤q) (hx : 1≤x) (hz : 1≤z)
    (g : 2*x≤27*r-9) : fit r q x z 13 := by
  have b := bounds hx (by decide : (1:Int)≤13)
  have l := Int.mul_le_mul_of_nonneg_left (show cl x 13*26≤27*r+15 by omega) (show 0≤q-13 by omega)
  have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤25*r-41 by omega)
  unfold fit H;grind

theorem fast (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (u : b (k+1)<a (k+1)) :
    a (k+1)+t k-a k≤7 ∧
    (b (k+1)=1 ∨ b (k+1)+t (k+1)-b (k+2)≤14) ∧
    (15≤t (k+1) → b (k+1)=1 ∨ b (k+1)+t (k+1)-b (k+2)≤13) := by
  have c:=s.go k (by omega)
  have f:=s.go (k+1) i
  have q:=enough c.hr l
  obtain ⟨m,n⟩:=mono s d i l h u
  have z:=s.on (k+1) (by omega)
  have g:=z.2.2;unfold sector at g
  have b7:=seven c.hr l c.hz (by omega : b (k+1)≤a k) (by omega)
  let W:=max (b (k+1)) (a k-t k+7)
  have w:=tightA s d i l h (by unfold W;omega : b (k+1)≤W)
    (better q c.hz c.hz (by omega) c.hx c.hx (by unfold W;omega) (by unfold W;omega) b7)
  unfold W at w
  have y : 15≤t (k+1) → b (k+1)=1 ∨ b (k+1)+t (k+1)-b (k+2)≤13 := by
    intro e
    have j: 1≤b (k+2) :=f.hz
    have a0:=thirteen c.hr e f.hx j (by omega)
    let U:=max 1 (b (k+2)-t (k+1)+13)
    have :=tightB s d i l h (by unfold U;omega : 1≤U)
      (better (enough c.hr h) f.hx f.hx (by omega) j j (by unfold U;omega) (by unfold U;omega) a0)
    unfold U at this;omega
  omega
end E612.Shore
