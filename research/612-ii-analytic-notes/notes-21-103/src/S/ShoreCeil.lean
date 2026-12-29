import BankJudge
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}

def cl (x p : Int) := (x-1)/p+1
def H (r q : Int) := (2*q-27)*r+9-q
def fit (r q x z p : Int) := 1≤p ∧ (q-p)*cl x p ≤ H r q+z

theorem bounds (hx : 1≤x) (hp : 1≤p) :
    1≤cl x p ∧ (cl x p-1)*p<x ∧ x≤cl x p*p := by
  have a : (x-1)/p*p≤x-1 := Int.ediv_mul_le _ (by omega)
  have b : x-1<((x-1)/p+1)*p := by
    have := Int.emod_lt_of_pos (x-1) (show 0<p by omega)
    have := Int.emod_add_mul_ediv (x-1) p
    grind
  have := Int.ediv_nonneg (show 0≤x-1 by omega) (show 0≤p by omega)
  unfold cl;rw [Int.add_sub_cancel];omega

theorem top (hx : 1≤x) (hp : 1≤p) (a : x≤i*p) : cl x p≤i := by
  have b:=(bounds hx hp).2.1
  by_cases f : i<cl x p
  · have := Int.mul_le_mul_of_nonneg_right (show i≤cl x p-1 by omega) (show 0≤p by omega)
    omega
  omega

theorem enough (hr : 16≤r) (hq : 14≤q) : 0≤H r q := by
  have := Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤2*r-1 by omega)
  unfold H;grind

theorem own (s : Window r L x y z R p q w) : fit r q x z p := by
  obtain ⟨i,a,b,c,h⟩:=s.a
  have u:=(bounds s.hx s.hp).2.2
  have f:=top s.hx s.hp b
  have h1 : i=cl x p := by
    by_cases g : cl x p<i
    · have := Int.mul_le_mul_of_nonneg_right (show cl x p≤i-1 by omega) (show 0≤p by have:=s.hp; omega)
      omega
    omega
  subst i
  have :=s.triple
  have : x+y-(2*r-cl x p)*q≤cl x p*p := by omega
  exact ⟨s.hp,by unfold H;grind⟩

theorem peak (f : fit r q x z p) (g : fit r q z x w) (hx : 1≤x) (hz : 1≤z) :
    (q-p-w)*max (cl x p) (cl z w)≤H r q := by
  have b:=(bounds hx f.1).2.2;have c:=(bounds hz g.1).2.2
  by_cases l : cl z w≤cl x p
  · rw [Int.max_eq_left l]
    have := Int.mul_le_mul_of_nonneg_right l (show 0≤w by have :=g.1;omega)
    have :=f.2;grind
  have l' : cl x p≤cl z w := by omega
  rw [Int.max_eq_right l']
  have := Int.mul_le_mul_of_nonneg_right l' (show 0≤p by have :=f.1;omega)
  have :=g.2;grind

theorem integerCap (s : Window r L x y z R p q w) (c : p+w<q) :
    max (cl x p) (cl z w) ≤ H r q/(q-p-w) := by
  have h:=peak (own s) (own (invert s)) s.hx s.hz
  rw [Int.mul_comm] at h
  exact (Int.le_ediv_iff_mul_le (by omega : 0<q-p-w)).mpr h

theorem relax (hr : 16≤r) (hq : 14≤q) (hx : 1≤x) (hz : 1≤z)
    (xy : x≤14*r) (tr : x+y+z=27*r-9+q) (hy : 1≤y) (f : fit r q x z p) :
    Bank.near r x y p q ∧ q*x+p*y≤2*r*p*q := by
  obtain ⟨hp,g⟩:=f
  have hc:=bounds hx hp
  have h : x+y-(2*r-cl x p)*q≤cl x p*p := by unfold H at g;grind
  have z1 : q*x+p*y≤2*r*p*q := by
    by_cases l : p≤q
    · have := HalfCore.pairSmall (by omega : 0<p) l hc.2.2 h;grind
    have := Int.mul_nonneg (show 0≤p-q by omega) (show 0≤x by omega)
    have := enough hr hq
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤H r q+z by omega)
    have := congrArg (fun n => p*n) tr
    unfold H at *;grind
  have z2 : cl x p≤2*r := by
    apply top hx hp
    by_cases l : x≤2*r*p
    · exact l
    have := Int.mul_pos (show 0<q by omega) (show 0<x-2*r*p by omega)
    have := Int.mul_pos hp hy;grind
  exact ⟨⟨cl x p,hc.2.1,hc.2.2,z2,by omega⟩,z1⟩
end E612.Shore
