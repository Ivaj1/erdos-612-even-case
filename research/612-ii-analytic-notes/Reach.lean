import Drift
namespace E612.Drift
open Seams
set_option maxHeartbeats 4000000
variable {r L x y z R p q w A B C H m e Z : Int}
-- b840 is 840 times the minimum required smaller coordinate.
def b840 (r S : Int) :=
  max 0 (min (120*(S-6*r)) (min (56*(4*S-33*r)) (105*(3*S-25*r))))
theorem line (a : Step r L x y z R p q w) (s : p+q+w≤27) :
    x+L≤13*r ∧ b840 r (x+L)≤840*L ∧ x-L≤11*r := by
  obtain ⟨t,_,v,g⟩ := shadow a s
  have h := (minimum_cap a).1 s
  have hl := a.left
  have hp := a.hp
  have hw := a.hw
  have hL := a.hL
  have hr := a.hr
  have := nn (show 0≤13-p-w by omega) (show 0≤r by omega)
  have i : x+L≤13*r := by grind
  suffices j : b840 r (x+L)≤840*L by
    unfold b840 at j
    exact ⟨i,j,by omega⟩
  unfold b840
  by_cases k : p≤8
  · have := nn (show 0≤8-p by omega) (show 0≤r by omega)
    have b : x≤8*r := by grind
    omega
  have l := nn (show 0≤p by omega) (show 0≤p-9 by omega)
  have l' := nn (show 0≤26-q-p by omega)
    (show 0≤x+L+(2*q-27)*r by
      have := nn (show 0≤2*q-27 by omega) (show 0≤r by omega)
      have := a.hx; omega)
  have g' : q*x≤(26-q)*(x+L+(2*q-27)*r) := by grind
  have n : q=14 ∨ q=15 ∨ q=16 ∨ q=17 := by omega
  rcases n with rfl|rfl|rfl|rfl <;> omega

theorem entry (a : Step r L x y z R p q w) (s : p+q+w≤27) (dir : L≤x) :
    let U := b840 r (x+L)
    0≤U ∧ U≤840*r ∧
    840*4*(x+L)+22*U ≤ 840*J r x L ∧
    840*(27*r-2*(x+L)-48)+U ≤ 840*Bands.slack r x L := by
  dsimp
  obtain ⟨k,v,d⟩ := line a s
  have := a.hL
  have := a.hx
  have := a.hr
  unfold Bands.slack room2 J bend b840 at *
  omega

theorem apex (a : Step r L x y z R p q w) (s : p+q+w<27) :
    (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
  obtain ⟨_,_,k,v⟩ := sum_pair a
  have h := (minimum_cap a).1 (by omega)
  have hr := a.hr
  have f := a.first
  have t := a.triple
  have hp := a.hp
  have := congrArg (fun b => p*b) t
  have g : q*x≤p*(x+z+(2*q-27)*r+9-q) := by grind
  have := Int.mul_le_mul_of_nonneg_left g (show 0≤q-p-w by omega)
  have := Int.mul_le_mul_of_nonneg_left v (show 0≤p by omega)
  apply Classical.byContradiction
  intro j
  have := Int.mul_pos (show 0<q by omega)
    (show 0<(q-p-w)*x-p*((2*q-27)*r+9-q) by omega)
  grind

theorem projection (a : Step r L x y z R p q w) (s : p+q+w<27) :
    let V := min z (L+8)
    0≤V ∧ J r x L≤J r x V ∧ x-L≤x-V+8 ∧
      (q-p-w)*x≤p*(2*q-27)*r ∧ (q-p-w)*V≤w*(2*q-27)*r ∧
      (q-p)*x≤p*(V+(2*q-27)*r) := by
  dsimp
  have l := a.left
  have k := a.hL
  have hz := a.hz
  have hp := a.hp
  have hw := a.hw
  have h := (minimum_cap a).1 (by omega)
  have t := apex a s
  have u := apex (flip a) (by omega)
  have g := (shadow a (by omega)).2.2.2
  have := nn (show 0≤q-9 by omega) (show 0≤p by omega)
  have := nn (show 0≤q-9 by omega) (show 0≤w by omega)
  have := nn (show 0≤q-p-w by omega) (show 0≤z-min z (L+8) by omega)
  have := nn (show 0≤p by omega) (show 0≤min z (L+8)-(L+9-p) by omega)
  refine ⟨by omega,?_,by omega,by grind,by grind,by grind⟩
  unfold J bend; omega

theorem tallSide (f : (q-p)*x≤p*(Z+H)) (g : (q-p-w)*Z≤w*H)
    (t : q≤2*p) (h : 1≤q-p-w) (v : 1≤w) :
    (q-p-w)*(x-Z)≤(p-w)*H := by
  have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
  have := Int.mul_le_mul_of_nonneg_left g (show 0≤2*p-q by omega)
  apply Classical.byContradiction
  intro k
  have := Int.mul_pos (show 0<q-p by omega)
    (show 0<(q-p-w)*(x-Z)-(p-w)*H by omega)
  grind

theorem shortSide (f : (q-p)*x≤p*(Z+H)) (t : 2*p≤q) (z0 : 0≤Z)
    {u k b : Int} (j : u≤4*x+k*Z+b) (k0 : 0≤k) :
    (q-p)*(x-Z)≤p*H ∧
    (4*p+k*(q-p))*(x-Z)+(q-2*p)*(u-b)≤(4+k)*p*H := by
  have := nn (show 0≤q-2*p by omega) z0
  have := Int.mul_le_mul_of_nonneg_left f (show 0≤4+k by omega)
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤q-2*p by omega)
  grind
end E612.Drift
