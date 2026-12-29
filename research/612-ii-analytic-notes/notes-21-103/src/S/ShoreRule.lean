import ShoreCeil
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}

theorem minor (h : 0≤H r q) (hx : 1≤x) (hz : 1≤z) (f : fit r q x z p) (l : 0≤i) (v0 : 0≤H r q+x+z-q*i) :
    x-i*p≤H r q+x+z-q*i := by
  have g:=f.2;have hp:=f.1
  by_cases c : p≤q
  · by_cases v : i≤cl x p
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤q-p by omega);grind
    have := (bounds hx hp).2.2
    have := Int.mul_le_mul_of_nonneg_right (show cl x p≤i by omega) (show 0≤p by omega)
    omega
  have := Int.mul_nonneg (show 0≤p-q by omega) l;grind

theorem center (hr : 16≤r) (hq : 14≤q) (hx : 1≤x) (hz : 1≤z)
    (tr : x+y+z=27*r-9+q) (hy : 1≤y)
    (f : fit r q x z p) (g : fit r q z x w) :
    ∃ j, HalfCore.Contact r x y z p q w j := by
  have h:=enough hr hq
  have eq : H r q+x+z=2*r*q-y := by unfold H;grind
  obtain ⟨j,a,b,c⟩ := Reef.ceilings hy (by omega : 1≤q) (show y≤2*r*q by omega)
  let i:=2*r-j
  have i0 : 0≤i := by unfold i;omega
  have l : H r q+x+z-q*i=j*q-y := by unfold i;grind
  have u:= minor h hx hz f i0 (by omega)
  have v:= minor h hz hx g i0 (by omega)
  have b2 : x-i*p+z-i*w≤j*q-y := by
    by_cases yx : x≤i*p
    · omega
    have k : i≤cl x p := by
      by_cases t : cl x p<i
      · have := Int.mul_le_mul_of_nonneg_right (show cl x p≤i by omega) (show 0≤p by have :=f.1;omega)
        have := (bounds hx f.1).2.2;omega
      omega
    have t : (q-p-w)*i≤H r q := by
      by_cases n : p+w≤q
      · have := Int.mul_le_mul_of_nonneg_left (show i≤max (cl x p) (cl z w) by omega)
          (show 0≤q-p-w by omega)
        have := peak f g hx hz;omega
      have := Int.mul_nonneg (show 0≤p+w-q by omega) i0;grind
    grind
  refine ⟨j,a,b,c,?_⟩
  change y+max 0 (x-i*p)+max 0 (z-i*w)≤j*q
  omega

theorem rule (hr : 16≤r) (hq : 14≤q) (hx : 1≤x) (hz : 1≤z)
    (hL : 1≤L) (hR : 1≤R) (st : sector r x L) (ed : sector r R z)
    (tr : x+y+z=27*r-9+q) (a : L+q=z+p) (b : R+q=x+w) :
    Window r L x y z R p q w ↔ fit r q x z p ∧ fit r q z x w := by
  constructor
  · exact fun s => ⟨own s,own (invert s)⟩
  rintro ⟨f,g⟩
  have sa := st;have bs := ed
  unfold sector at sa bs
  have :=f.1
  have hy : 1≤y := by omega
  obtain ⟨i,t⟩:=relax hr hq hx hz (by omega) tr hy f
  obtain ⟨j,u⟩:=relax hr hq hz hx (by omega) (by omega : z+y+x=27*r-9+q) hy g
  exact ⟨⟨hr,hL,hx,hy,hz,hR,f.1,by omega,g.1,tr,a,b,t,by grind,st,ed⟩,i,
    center hr hq hx hz tr hy f g,j⟩

theorem better (h : 0≤H r q) (hx : 1≤x) (hy : 1≤y) (e : y≤x) (hz : 1≤z)
    (u : 1≤R) (v : p≤w) (g : z+p≤R+w) (f : fit r q x z p) :
    fit r q y R w := by
  have hp :=f.1
  have hc :=bounds hx hp
  have m : cl y w≤cl x p := by
    have := Int.mul_le_mul_of_nonneg_left v (show 0≤cl x p by omega)
    exact top hy (by omega) (by omega)
  refine ⟨by omega,?_⟩
  by_cases a : w≤q
  · have := Int.mul_le_mul_of_nonneg_left m (show 0≤q-w by omega)
    have := Int.mul_le_mul_of_nonneg_left (show 1≤cl x p by omega) (show 0≤w-p by omega)
    have :=f.2;grind
  have := Int.mul_nonneg (show 0≤w-q by omega)
    (show 0≤cl y w by have := (bounds hy (show 1≤w by omega)).1;omega)
  grind
end E612.Shore
